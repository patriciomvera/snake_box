import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s47004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16712016089) (lf 57349) (lf 57349)) (node (lf 123158188490896) (lf 9297870661063897497616) (lf 123158188490896) (lf 123158188490896)) (node (lf 1630279) (lf 7527172400960118521908) (lf 1630279) (lf 1630279)) (node (lf 6241820749) (lf 972886381565771846) (lf 6241820749) (lf 6241820749))) (node (node (lf 110510650499205) (lf 3547567) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 128656552321162) (lf 891797947497889800) (lf 128656552321162) (lf 128656552321162)) (node (lf 7852564549) (lf 936823494652772360) (lf 7852564549) (lf 7852564549))) (node (node (lf 711647915559436422) (lf 3440955) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 6936804533563976614036) (lf 2031736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085524113) (lf 1130531059349127182) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104127590573) (lf 9076734911060837531662) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832446984211) (lf 3195245) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575925) (lf 136350046027806) (lf 4362575925) (lf 4362575925)) (node (lf 135804116164807) (lf 1044925283906158628) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150688575524852891828) (lf 7969930289725995352120) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2483101701) (lf 14020088513050675216444) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682631049348) (lf 9371756716550672252944) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933703852103) (lf 109964048269376) (lf 48933703852103) (lf 48933703852103)) (node (lf 6510338135) (lf 1062963871671484496) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217674763) (lf 3457297) (lf 42334217674763) (lf 42334217674763)) (node (lf 130854635823246) (lf 139649654702126) (lf 130854635823246) (lf 130854635823246)) (node (lf 112713566560397) (lf 1107970729612066824) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986815079) (lf 6051171644292049518604) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035389073414974177288) (lf 3162439) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669463) (lf 98966515908636) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309182611) (lf 1130511268542185492) (lf 16309182611) (lf 16309182611)) (node (lf 140203773452463) (lf 9076536757075279380502) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963857191810515078) (lf 3424633) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12684992669) (lf 7527172396562072010796) (lf 12684992669) (lf 12684992669)) (node (lf 53332287348809) (lf 138002668584998) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204444672231) (lf 9002947965552190685254) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 13221666949) (lf 140204310388927) (lf 13221666949) (lf 13221666949)) (node (lf 127555698196616) (lf 9298275985030361579536) (lf 127555698196616) (lf 127555698196616)) (node (lf 114912455614661) (lf 9150539935839179931724) (lf 114912455614661) (lf 114912455614661)) (node (lf 12986944728738600517712) (lf 1130533264412213352) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743109) (lf 3408159) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170899) (lf 138550679928886) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 1130517865075179532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1908841) (lf 9002947933666353479692) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3424597) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732695604) (lf 9150548916650155622428) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 121510599237829) (lf 85222217793558) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880243) (lf 7969822192339821985828) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038606868) (lf 3539327) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 9150395804158429397038) (lf 12953575583) (lf 12953575583)) (node (lf 136903762026697) (lf 891813891691561016) (lf 136903762026697) (lf 136903762026697)) (node (lf 9150697582724241866934) (lf 9076897092324469669996) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13355786375) (lf 139654621561024) (lf 13355786375) (lf 13355786375)) (node (lf 4094009381) (lf 95668115193886) (lf 4094009381) (lf 4094009381)) (node (lf 128107668971721) (lf 138004682096667) (lf 128107668971721) (lf 128107668971721)) (node (lf 1594336947366314084) (lf 1130537662861443182) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 25840603766799) (lf 3244331) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 116561923440716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879407054862) (lf 738675560569667598) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040960235) (lf 7969732108252646506510) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 3440993) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 95668115193886) (lf 1564861) (lf 1564861)) (node (lf 65426915254343) (lf 1130534358420930582) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 7969930278730879074340) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 122606218043535) (lf 139647641436176) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565911115726917) (lf 7896107279136445759534) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1810587) (lf 936856485035114564) (lf 1810587) (lf 1810587)) (lf 13872496542763149099064)))) (node (node (node (node (lf 155659) (lf 9187586568371679461560) (lf 155659) (lf 155659)) (node (lf 1315106069726666756) (lf 7527046280379342618640) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 118210990497927) (lf 9372080995515052818484) (lf 118210990497927) (lf 118210990497927)) (node (lf 6241755165) (lf 1062958374113345606) (lf 6241755165) (lf 6241755165))) (node (node (lf 1138699) (lf 3227913) (lf 1138699) (lf 1138699)) (node (lf 3154436111) (lf 136350985551916) (lf 3154436111) (lf 3154436111)) (node (lf 44535388872717) (lf 972852292208517128) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443580645) (lf 7305793433487435923464) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206178758790) (lf 3375425) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 139654620758136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734800) (lf 1130534357884059662) (lf 123159329734800) (lf 123159329734800)) (node (lf 1135037413930598572) (lf 7231862348601457147924) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10256777031044682629126) (lf 3342703) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094074925) (lf 6641611587432091074604) (lf 4094074925) (lf 4094074925)) (node (lf 122609976533143) (lf 1071946881670430756) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827109511283) (lf 9076861034940148318264) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 4630618117) (lf 16980549853) (lf 4630618117) (lf 4630618117)) (node (lf 1324114368627269638) (lf 7379562399781945344016) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 48933166964745) (lf 9372062987713613070400) (lf 48933166964745) (lf 48933166964745)) (node (lf 778327) (lf 1130537660848177232) (lf 778327) (lf 778327))) (node (node (lf 42334217707533) (lf 3277077) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362461201) (lf 117659824472116) (lf 4362461201) (lf 4362461201)) (node (lf 114912724033677) (lf 1130484879725854732) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927751) (lf 7969660049559096819724) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956873) (lf 3293511) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 9297978754052024352796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158293) (lf 1130517865612050452) (lf 64327135158293) (lf 64327135158293)) (node (lf 139654017663150) (lf 7969930271034297679894) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7896026205551422750854) (lf 3375485) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 7822338316140471222316) (lf 4362592311) (lf 4362592311)) (node (lf 66526963769429) (lf 127553751547942) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775440055) (lf 8560262142076933308496) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1006706695) (lf 17114833089) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 95667980976156) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 138552156323916) (lf 119311039013063) (lf 119311039013063)) (node (lf 1585320401457315920) (lf 1130537662458789992) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112711552868493) (lf 3178789) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308920467) (lf 116561118134336) (lf 16308920467) (lf 16308920467)) (node (lf 5436399631) (lf 1130531059214909452) (lf 5436399631) (lf 5436399631)) (node (lf 1621361843598311496) (lf 9002983962463372509196) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 14161207443) (lf 3178841) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 9372062967922403770396) (lf 12953526455) (lf 12953526455)) (node (lf 134704738771093) (lf 1130511268676403222) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415253) (lf 7969876235535350530084) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14832345229) (lf 95667175669776) (lf 14832345229) (lf 14832345229)) (node (lf 17114325175) (lf 7896026214343152943150) (lf 17114325175) (lf 17114325175)) (node (lf 1117015867454570696) (lf 972878684984377400) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 66528440393833))) (node (node (node (lf 891795199122014343) (lf 3195139) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 59926403915789) (lf 109961766567966) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 698136016694919176) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925351) (lf 1130538762775740532) (lf 1925351) (lf 1925351))) (node (node (lf 2080497675) (lf 3309873) (lf 2080497675) (lf 2080497675)) (node (lf 101716973740181) (lf 138552156323916) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 137998239055886) (lf 5436448841) (lf 5436448841)) (node (lf 16040943787) (lf 9076536752677232869390) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670533) (lf 3539297) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056381) (lf 9297969747952281223198) (lf 2056381) (lf 2056381)) (node (lf 65426781003799) (lf 90170355662884) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028053) (lf 9002947946860493013028) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15100797085) (lf 7379400270195359711248) (lf 15100797085) (lf 15100797085)) (node (lf 11953940565911115702276) (lf 9150503890549486485550) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1826971) (lf 1044942876092203076) (lf 1826971) (lf 1826971)) (lf 16712130793)))) (node (node (node (node (lf 1204357) (lf 1007731) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 6715398548333900709904) (lf 15369347237) (lf 15369347237)) (node (lf 126457260597382) (lf 9150485880549023481910) (lf 126457260597382) (lf 126457260597382)) (node (lf 14832804045) (lf 1098987171132375110) (lf 14832804045) (lf 14832804045))) (node (node (lf 9597722763) (lf 3440907) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 105564793733166) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344237589254090412032012) (lf 1044920334828765192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676933) (lf 7674737322161552801800) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898509) (lf 3522881) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 86871887822876) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 1130538755930636302) (lf 5839167571) (lf 5839167571)) (node (lf 1135037413527748780) (lf 7969930269934786052116) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 100615985488019) (lf 3309941) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107757) (lf 95669054717996) (lf 8389107757) (lf 8389107757)) (node (lf 8191327264458147414166) (lf 1107975678689460260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975260727) (lf 7969930296323065118788) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 9463472261) (lf 14093884496544902529118) (lf 9463472261) (lf 9463472261)) (node (lf 15637880997) (lf 109960827043856) (lf 15637880997) (lf 15637880997)) (node (lf 44535120437257) (lf 9298113886230101524552) (lf 44535120437257) (lf 44535120437257)) (node (lf 778271) (lf 1062968269717995608) (lf 778271) (lf 778271))) (node (node (lf 81000834017446539126980612) (lf 3326231) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 167128854790160) (lf 139650057355316) (lf 167128854790160) (lf 167128854790160)) (node (lf 130306960629957) (lf 85221546704908) (lf 130306960629957) (lf 130306960629957)) (node (lf 6912794663) (lf 7674584201973245181964) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697043081) (lf 3359055) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 7822320292945868685340) (lf 1515577) (lf 1515577)) (node (lf 64327403610133) (lf 1130531059751780372) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 936838887815561252) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286299) (lf 3473789) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 9298077842039919706156) (lf 4228309039) (lf 4228309039)) (node (lf 123709622509781) (lf 130852286480422) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805995245751) (lf 9003056057440805912656) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1543626759) (lf 16980582625) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 112160655638556) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 139652204838996) (lf 119310502125705) (lf 119310502125705)) (node (lf 15101272273) (lf 1130534364192292972) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552966797) (lf 3309861) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864371) (lf 138551351017536) (lf 64325255864371) (lf 64325255864371)) (node (lf 5033746447) (lf 1130534357749841932) (lf 5033746447) (lf 5033746447)) (node (lf 15638257865) (lf 6051207674188580175886) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190509587) (lf 3359067) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184565) (lf 7527046288075924013086) (lf 136902151184565) (lf 136902151184565)) (node (lf 9003002018649834406084) (lf 1130517865746268182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867061) (lf 9076680879959936892964) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551960965571011592206) (lf 109960827043856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 9297978763947629002798) (lf 1581121) (lf 1581121)) (node (lf 761931) (lf 1130533261190987832) (lf 761931) (lf 761931)) (lf 66528440164409))) (node (node (node (lf 9740205138888510980100) (lf 3293443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 136350046027806) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769480) (lf 698140414741495816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876069) (lf 7674485120582419595272) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365067) (lf 3408183) (lf 87420906365067) (lf 87420906365067)) (node (lf 103916265447589) (lf 136353669906516) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223377) (lf 1130511268139532302) (lf 6510223377) (lf 6510223377)) (node (lf 68726792429645) (lf 7969822180245194080270) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 954848892909928580) (lf 3309923) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2056383) (lf 7896107270340352737310) (lf 2056383) (lf 2056383)) (node (lf 119311441748167) (lf 891802890870751259) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641074869) (lf 8781695104366632828964) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12953297041) (lf 6346391609265000529936) (lf 12953297041) (lf 12953297041)) (node (lf 125907571875973) (lf 136351119769646) (lf 125907571875973) (lf 125907571875973)) (node (lf 2056395) (lf 1071964473856475204) (lf 2056395) (lf 2056395)) (lf 136905775456441)))) (node (node (node (node (lf 80273610948740) (lf 2056435) (lf 80273610948740) (lf 80273610948740)) (node (lf 99517413499013) (lf 95667175669776) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 117659958689846) (lf 44535120453701) (lf 44535120453701)) (node (lf 14832738461) (lf 972891879123910736) (lf 14832738461) (lf 14832738461))) (node (node (lf 7453250302387237781643) (lf 3244301) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 104465350082702) (lf 117659421818926) (lf 104465350082702) (lf 104465350082702)) (node (lf 114912724082885) (lf 1071941932593037320) (lf 114912724082885) (lf 114912724082885)) (node (lf 15369543845) (lf 9002947931467330224136) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140957193) (lf 3227973) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 6715398554930970476572) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309199059) (lf 85222083575828) (lf 16309199059) (lf 16309199059)) (node (lf 8523735143) (lf 7305649325995941199894) (lf 8523735143) (lf 8523735143))) (node (node (lf 118208171532423) (lf 3252619) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980123837) (lf 9297969755648862617644) (lf 16980123837) (lf 16980123837)) (node (lf 9076798001593970114710) (lf 138001863180326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113038991888536552793096246) (lf 9076861041537218084932) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 10000375941) (lf 17114783983) (lf 10000375941) (lf 10000375941)) (node (lf 15570763940) (lf 9371900831738748370960) (lf 15570763940) (lf 15570763940)) (node (lf 57730333810761) (lf 9298276015816687157320) (lf 57730333810761) (lf 57730333810761)) (node (lf 14967038111) (lf 1130537661385048152) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049483) (lf 3473693) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691421747) (lf 116560447045686) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 1130511268005314572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577847527) (lf 7674728317161321299980) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 3293523) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 9371864809538799108124) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311307530437) (lf 1098963531162615828) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896691) (lf 1098968476816818212) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 136904298930391) (lf 135250333057062) (lf 136904298930391) (lf 136904298930391)) (node (lf 135805189939383) (lf 9076870055333542608976) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764917767) (lf 139654890193120) (lf 4764917767) (lf 4764917767)) (node (lf 3020251149) (lf 136349911810076) (lf 3020251149) (lf 3020251149)) (node (lf 114912455598217) (lf 139654620758136) (lf 114912455598217) (lf 114912455598217)) (node (lf 843877) (lf 1108015261108060268) (lf 843877) (lf 843877))) (node (node (lf 7527046286980976582794) (lf 3227943) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64325255864341) (lf 117661166649416) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449665551) (lf 1130538755796418572) (lf 7449665551) (lf 7449665551)) (node (lf 16712016073) (lf 6789140487533087719438) (lf 16712016073) (lf 16712016073))) (node (node (lf 10182981046450943836164) (lf 3490139) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516157) (lf 9297933719155262193694) (lf 516157) (lf 516157)) (node (lf 9003002017000365523092) (lf 1130531059885998102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434528969722038816768052) (lf 8707755005684329529380) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12819095703) (lf 123154966773776) (lf 12819095703) (lf 12819095703)) (node (lf 12953559225) (lf 105564793733166) (lf 12953559225) (lf 12953559225)) (node (lf 1827037) (lf 1107986673805738040) (lf 1827037) (lf 1827037)) (lf 66527500640313))) (node (node (node (lf 9731907719) (lf 3416479) (lf 9731907719) (lf 9731907719)) (node (lf 1062944631225090188) (lf 98967589650476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 614411) (lf 137997836402696) (lf 614411) (lf 614411)) (node (lf 7047258149) (lf 7305586267904576503816) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938927759) (lf 3277113) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025301) (lf 136353804124246) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396644407632368042000) (lf 1130517865209397262) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104127639757) (lf 7969885230639977381902) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087519248516) (lf 3228009) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1400987) (lf 9150539910550412492830) (lf 1400987) (lf 1400987)) (node (lf 122610110881943) (lf 936838892849070116) (lf 122610110881943) (lf 122610110881943)) (node (lf 134705544077493) (lf 972891874627551270) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 105563720745104) (lf 7526983229984559317008) (lf 105563720745104) (lf 105563720745104)) (node (lf 954875284611965060) (lf 7527091336166825705524) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6510321749) (lf 1107993270875504708) (lf 6510321749) (lf 6510321749)) (lf 16712114361))))) (node (node (node (node (node (lf 90117) (lf 16712016057) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 6420241635954756255760) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 9298077846437966217268) (lf 5839069255) (lf 5839069255)) (node (lf 8389369941) (lf 1130522267014070342) (lf 8389369941) (lf 8389369941))) (node (node (lf 13490004101) (lf 3383707) (lf 13490004101) (lf 13490004101)) (node (lf 3154468903) (lf 116559775957036) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 1130512367248523272) (lf 1679437) (lf 1679437)) (node (lf 7852564517) (lf 972852292208607240) (lf 7852564517) (lf 7852564517))) (node (node (lf 783705509597364358) (lf 3473723) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 2064508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 1062934733740933134) (lf 123159329734856) (lf 123159329734856)) (node (lf 130307497500845) (lf 8560262105793049591822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836371463) (lf 3244397) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575917) (lf 138549069316126) (lf 4362575917) (lf 4362575917)) (node (lf 118211661586583) (lf 1130531060825522212) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298262528114529304756) (lf 8560226100085774745656) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630585349) (lf 14020088513050138345532) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199943) (lf 7527091316375616405520) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 112163071557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 794719) (lf 1130533262801600592) (lf 794719) (lf 794719))) (node (node (lf 15944059559941) (lf 3522833) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 100067638165556) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 1130538755527983112) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047274567) (lf 7674485122781442850828) (lf 7047274567) (lf 7047274567))) (node (node (lf 79724190736521) (lf 3211591) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968418967) (lf 7379517370382741323804) (lf 135801968418967) (lf 135801968418967)) (node (lf 1089988771796639890) (lf 891797948303196180) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139654017663206) (lf 891795194289373206) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 963870386419851410) (lf 3449251) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091053) (lf 7822320301741961707564) (lf 16980091053) (lf 16980091053)) (node (lf 66526963769431) (lf 118757658394662) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204444672215) (lf 8560262136579375169606) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 13221798021) (lf 9408965512754617893054) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 9372080975723843518480) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 9298113888429124780108) (lf 119310502125765) (lf 119310502125765)) (node (lf 12986944728738600517712) (lf 1071984265065775208) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787525) (lf 3440927) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308936883) (lf 139650191573046) (lf 16308936883) (lf 16308936883)) (node (lf 5436432455) (lf 972862741059141644) (lf 5436432455) (lf 5436432455)) (node (lf 1621361843598311524) (lf 9076734909961325903884) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 12013707411) (lf 3539285) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 138548935098396) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510599237781) (lf 137998775926806) (lf 121510599237781) (lf 121510599237781)) (node (lf 16309182643) (lf 8560118002699601379364) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038606860) (lf 85771570872336) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114341567) (lf 9297969756748374245422) (lf 17114341567) (lf 17114341567)) (node (lf 1008925627905638600) (lf 1130512370469748792) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 9372063017957162926262))) (node (node (node (lf 10134610055) (lf 138555109933248) (lf 10134610055) (lf 10134610055)) (node (lf 3020201997) (lf 98966650126366) (lf 3020201997) (lf 3020201997)) (node (lf 119311039013001) (lf 135250333098102) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892581) (lf 1108016360619688046) (lf 1892581) (lf 1892581))) (node (node (lf 2080514063) (lf 3178801) (lf 2080514063) (lf 2080514063)) (node (lf 93091568025196665124454420) (lf 117661435084876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12322920488879407022094) (lf 738668412469018638) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15906726091) (lf 8560027918612425900046) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670547) (lf 3473761) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548467) (lf 7379508364282998194206) (lf 1548467) (lf 1548467)) (node (lf 48934106488855) (lf 1130537656955863062) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 8560226089090658467876) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140077751713934) (lf 5829873768000938803216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953868503918762827780) (lf 109962840309806) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1827027) (lf 1130517868833275972) (lf 1827027) (lf 1827027)) (lf 16712130805)))) (node (node (node (node (lf 1161938600137375748) (lf 2056315) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1315106070263537668) (lf 94567664025616) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 127008023044231) (lf 7527172402059630149686) (lf 127008023044231) (lf 127008023044231)) (node (lf 8389369885) (lf 1130533262130511942) (lf 8389369885) (lf 8389369885))) (node (node (lf 1006739467) (lf 3260681) (lf 1006739467) (lf 1006739467)) (node (lf 7449468967) (lf 138550008840236) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162573) (lf 972862740790706184) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241477) (lf 7674728314962298044424) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 3408193) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 139654889193596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329702032) (lf 1098963530759962638) (lf 123159329702032) (lf 123159329702032)) (node (lf 1067481769849749676) (lf 7305649324896429572116) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10256777044238822162438) (lf 3482023) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074909) (lf 7379481350381815316524) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068439) (lf 1130534359360454692) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827109511255) (lf 7674737355146901635140) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 2483200005) (lf 16980484317) (lf 2483200005) (lf 2483200005)) (node (lf 1324114369164140550) (lf 7822284257551779889168) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 57729259986953) (lf 9372081002112122585152) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523604055) (lf 1130538760359821392) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217805837) (lf 3162391) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362444817) (lf 1474612) (lf 4362444817) (lf 4362444817)) (node (lf 130306960662733) (lf 698140415009931276) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927719) (lf 7674521151578461880332) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059465) (lf 3342663) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107986675685277846) (lf 9371765730346996776988) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51133264076869) (lf 972862741596012564) (lf 51133264076869) (lf 51133264076869)) (node (lf 139654017630382) (lf 8560226081394077073430) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 8265060173910305767468) (lf 4362592303) (lf 4362592303)) (node (lf 66526963769417) (lf 138004279394342) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775308983) (lf 8781623070961850581072) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1543577607) (lf 17114800353) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 100066027552796) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 139651667968076) (lf 128107132035271) (lf 128107132035271)) (node (lf 1585320401323098192) (lf 1108013062084804712) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 95118293049477) (lf 3195173) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089971177462849682) (lf 117660629778496) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6376005647) (lf 1062934733606715404) (lf 6376005647) (lf 6376005647)) (node (lf 1621361843598295112) (lf 9076861010750892507148) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 7748434236364146507923) (lf 3211609) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 9372080982320913285148) (lf 136902151184567) (lf 136902151184567)) (node (lf 134705007206597) (lf 891797948437413910) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329415221) (lf 8560172045895129923620) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 121506572181645) (lf 98965710602256) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226783) (lf 8264961095818015064110) (lf 12819226783) (lf 12819226783)) (node (lf 1117015867454554312) (lf 1130522266074546232) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 66528440393785))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 112160789856286) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 1130481580922486792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990887) (lf 5239505895649074839560) (lf 1990887) (lf 1990887))) (node (node (lf 2080497671) (lf 3195187) (lf 2080497671) (lf 2080497671)) (node (lf 99517816152213) (lf 139651667968076) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 828747553117241358) (lf 6510223437) (lf 6510223437)) (node (lf 9224444023324234301610) (lf 936826793187655694) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136348821) (lf 3162467) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 7822239229252087496734) (lf 1564851) (lf 1564851)) (node (lf 65426780905495) (lf 137999715450916) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028021) (lf 9076734923155465437220) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12953313425) (lf 85771570872336) (lf 12953313425) (lf 12953313425)) (node (lf 117111747322053) (lf 116559910174766) (lf 117111747322053) (lf 117111747322053)) (node (lf 1728715) (lf 1130531062973005892) (lf 1728715) (lf 1728715)) (lf 16712130777)))) (node (node (node (node (lf 1138823) (lf 1007723) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 7379481334988652527632) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575462789254) (lf 9298059833138968330294) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980353237) (lf 1130537660177088582) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624254603) (lf 3457291) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 109962840309806) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 1130531058946473992) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676901) (lf 7969885227341442498568) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140973577) (lf 3547567) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508503) (lf 7379472334386467536924) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704933395) (lf 1130485979774369812) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 9076861015148939018260) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 3342709) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107741) (lf 7527082324569524437036) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061571222) (lf 1130538757407031332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 65428660084791) (lf 8560226106682844512324) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 10000343173) (lf 14093884496544902398014) (lf 10000343173) (lf 10000343173)) (node (lf 15637717129) (lf 9150485859658302554128) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745221) (lf 136352864600136) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523603999) (lf 1130533263338471512) (lf 8523603999) (lf 8523603999))) (node (node (lf 86321394720907) (lf 3375389) (lf 86321394720907) (lf 86321394720907)) (node (lf 167130062766096) (lf 105565330604086) (lf 167130062766096) (lf 167130062766096)) (node (lf 121509793800333) (lf 137998104838156) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927463) (lf 7969732107153134878732) (lf 16040927463) (lf 16040927463))) (node (node (lf 14026940557) (lf 3408207) (lf 14026940557) (lf 14026940557)) (node (lf 35737953558581) (lf 109961632350236) (lf 35737953558581) (lf 35737953558581)) (node (lf 51132995510293) (lf 1062934734143586324) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896979) (lf 972867685371396132) (lf 7986896979) (lf 7986896979))) (node (node (lf 1302683) (lf 3506557) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 9371900847131911159852) (lf 4228309023) (lf 4228309023)) (node (lf 119311441764553) (lf 138004682096678) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310323415) (lf 9076843033735778336848) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2617368583) (lf 16980582593) (lf 2617368583) (lf 2617368583)) (node (lf 1053937981860438154) (lf 116558702215196) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595147913) (lf 9298276022413756923988) (lf 128106595147913) (lf 128106595147913)) (node (lf 15101272273) (lf 1099008061853302892) (lf 15101272273) (lf 15101272273))) (node (node (lf 6346382602072256233604) (lf 3326245) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 29140480991253) (lf 139650862661696) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449698319) (lf 1098963530625744908) (lf 7449698319) (lf 7449698319)) (node (lf 136904835899593) (lf 7674521152677973508110) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46732801122323) (lf 3391835) (lf 46732801122323) (lf 46732801122323)) (node (lf 16711622837) (lf 7822194193255813709854) (lf 16711622837) (lf 16711622837)) (node (lf 8117540287063797563540) (lf 972862741730230294) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528305913909) (lf 7674737337554715590692) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551960982613777399830) (lf 112159850332176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575929) (lf 9371765740242601426990) (lf 4362575929) (lf 4362575929)) (node (lf 778323) (lf 1071957876786708536) (lf 778323) (lf 778323)) (lf 66528306077785))) (node (node (node (lf 1188989884648439812) (lf 3318163) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130303739076749) (lf 138549069316126) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 1130485978969063432) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315726437) (lf 7969633025762309292040) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387275) (lf 3424567) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447573) (lf 138552693194836) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 891797947900542990) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792429613) (lf 7674728318260832927758) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 954862087519248530) (lf 3342691) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466539) (lf 9298059819944828796958) (lf 1466539) (lf 1466539)) (node (lf 119311441748119) (lf 891802896575283236) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461525) (lf 9003056033251550101540) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15100780689) (lf 6420178585559972954128) (lf 15100780689) (lf 15100780689)) (node (lf 125908377247941) (lf 139649654702126) (lf 125908377247941) (lf 125908377247941)) (node (lf 1663131) (lf 1130534361507938372) (lf 1663131) (lf 1663131)) (lf 136905775325369)))) (node (node (node (node (lf 1089541) (lf 2056427) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 9297942718657935556624) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 9150548930943806783542) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980353181) (lf 1130522267685158992) (lf 16980353181) (lf 16980353181))) (node (node (lf 1155085) (lf 3162383) (lf 1155085) (lf 1155085)) (node (lf 130854635823274) (lf 1425454) (lf 130854635823274) (lf 130854635823274)) (node (lf 130306155323595) (lf 1130534357481406472) (lf 130306155323595) (lf 130306155323595)) (node (lf 9003074085041038983332) (lf 9076734907762302648328) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361882121) (lf 3260741) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 7379481341585722294300) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 137998641709076) (lf 14295916691) (lf 14295916691)) (node (lf 8523735087) (lf 7674584207470803320854) (lf 8523735087) (lf 8523735087))) (node (node (lf 118209782210711) (lf 3277175) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 7379517379178834346028) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 108862053597222) (lf 1777753) (lf 1777753)) (node (lf 140204444672243) (lf 7969930297422576746566) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 11074117765) (lf 17114718431) (lf 11074117765) (lf 11074117765)) (node (lf 15570600072) (lf 117657408552976) (lf 15570600072) (lf 15570600072)) (node (lf 48933703852041) (lf 9372062992111659581512) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114587295) (lf 1108004265991782488) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093899) (lf 3490077) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691405331) (lf 117659958689846) (lf 3691405331) (lf 3691405331)) (node (lf 8707800064226900869260) (lf 891797947766325260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911047) (lf 7969876222341210996748) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 3342675) (lf 1543675923) (lf 1543675923)) (node (lf 1405158271937331252) (lf 116558702215196) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311307530389) (lf 1130537656821645332) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662547) (lf 1107975676205776932) (lf 16443662547) (lf 16443662547))) (node (node (lf 33537050976269) (lf 3408255) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341855) (lf 6715425586424339398702) (lf 8523341855) (lf 8523341855)) (node (lf 136903762043081) (lf 138005219033126) (lf 136903762043081) (lf 136903762043081)) (node (lf 9372063017957968363734) (lf 9076861052532334362712) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 4765048839) (lf 139654890193088) (lf 4765048839) (lf 4765048839)) (node (lf 7315234859) (lf 138548935098396) (lf 7315234859) (lf 7315234859)) (node (lf 128107668906181) (lf 85221278965768) (lf 128107668906181) (lf 128107668906181)) (node (lf 876645) (lf 1108015258960576620) (lf 876645) (lf 876645))) (node (node (lf 7527046286980775231620) (lf 3260711) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 1638472) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054918) (lf 698140415144149006) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1117020816129425608) (lf 7231862345302922264590) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10182981059645553156114) (lf 3318163) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 516147) (lf 6715398556030482104350) (lf 516147) (lf 516147)) (node (lf 9003002018649834291348) (lf 1062934734277804054) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104933028083) (lf 8781541981979301953572) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14966579351) (lf 1179664) (lf 14966579351) (lf 14966579351)) (node (lf 1581241) (lf 9150449847353957941294) (lf 1581241) (lf 1581241)) (node (lf 1810643) (lf 1130538758749208632) (lf 1810643) (lf 1810643)) (lf 13872496543863466164312))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877763674252) (lf 100067101294636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 828747552714588168) (lf 15772262603) (lf 15772262603)) (node (lf 7852630117) (lf 7969669054559328321544) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938911371) (lf 3309881) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 972862741193359374) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127639725) (lf 7969930266636251168782) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 3260777) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 9298113863140357341214) (lf 2056363) (lf 2056363)) (node (lf 135804250415303) (lf 1130517866685792292) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618513108) (lf 1071971067906097190) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 123155906789520) (lf 7822131135164449013776) (lf 123155906789520) (lf 123155906789520)) (node (lf 1026932878649892996) (lf 7896026217641687826484) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510321741) (lf 1130538759554515012) (lf 6510321741) (lf 6510321741)) (lf 136905641238745))))) (node (node (node (node (node (lf 155653) (lf 16711884985) (lf 155653) (lf 155653)) (node (lf 1315079681447600132) (lf 6715389541134645952528) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12027736550504451858438) (lf 138550545711156) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 6241820701) (lf 1044943975603830854) (lf 6241820701) (lf 6241820701))) (node (node (lf 13490069641) (lf 3178761) (lf 13490069641) (lf 13490069641)) (node (lf 3154468879) (lf 117659287601196) (lf 3154468879) (lf 3154468879)) (node (lf 59928551710733) (lf 936833943771676680) (lf 59928551710733) (lf 59928551710733)) (node (lf 6778560549) (lf 7674674271766769500168) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206245908618) (lf 3506491) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424759956) (lf 2080894) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229187940496) (lf 1130533258372415502) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104127393965) (lf 8707836058382994440206) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 3309933) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575901) (lf 139648580960286) (lf 4362575901) (lf 4362575901)) (node (lf 135804116164759) (lf 1062939682415673380) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040562678857908) (lf 9002947957855609290808) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1409392645) (lf 114852565098911132447113276) (lf 1409392645) (lf 1409392645)) (node (lf 1324087980348203014) (lf 100065222246416) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 44535120453641) (lf 9298113881832055013440) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523620447) (lf 1071971070926241872) (lf 8523620447) (lf 8523620447))) (node (node (lf 24740957921293) (lf 3424531) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362461229) (lf 105565196386356) (lf 4362461229) (lf 4362461229)) (node (lf 121510062301381) (lf 698136016963354636) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047274535) (lf 7969633027961332547596) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956877) (lf 3227975) (lf 9731956877) (lf 9731956877)) (node (lf 855785096552530070) (lf 7822239228152575868956) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1744981) (lf 1130512368053829652) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 936831191234166806) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870385950048390) (lf 3187075) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091037) (lf 109962706092076) (lf 16980091037) (lf 16980091037)) (node (lf 66526426882121) (lf 118755510911014) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204444672183) (lf 8707836089169320017990) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 7231862348606289805445) (lf 17114833145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 86871887822876) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 9371900864724097204300) (lf 128106595147973) (lf 128106595147973)) (node (lf 1585320401457348696) (lf 1130534363923857512) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95118293082253) (lf 3473695) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 109964048269376) (lf 12282388627) (lf 12282388627)) (node (lf 6376005703) (lf 1130522263121756172) (lf 6376005703) (lf 6376005703)) (node (lf 1621353597059760200) (lf 8560262104693537964044) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161191059) (lf 3359063) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 139648446742556) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 1130504671606538262) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 7305793448880598712356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663780156267462668) (lf 86871082516496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 7379517380278345973806) (lf 12819292335) (lf 12819292335)) (node (lf 1117015867454570708) (lf 936849887965347896) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 9372058511608756486326))) (node (node (node (lf 13355835527) (lf 3162371) (lf 13355835527) (lf 13355835527)) (node (lf 7315234853) (lf 100066161770526) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035209) (lf 698134917183275016) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925349) (lf 1130538762373087342) (lf 1925349) (lf 1925349))) (node (node (lf 3154255887) (lf 3211569) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593222676) (lf 1671244) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12322920488879004368910) (lf 1130493675953225742) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15906726059) (lf 8781388847497343172622) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 3490145) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548459) (lf 7822230222052832739358) (lf 1548459) (lf 1548459)) (node (lf 65426915254295) (lf 1107970730551590934) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 8707800041680603316260) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671595665) (lf 6715317483540607893520) (lf 10671595665) (lf 10671595665)) (node (lf 11953940561512800755716) (lf 9150485876150976970798) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1827019) (lf 972885282054144068) (lf 1827019) (lf 1827019)) (lf 136905775554793)))) (node (node (node (node (lf 1106053) (lf 1024123) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 9297933711458680799248) (lf 12148121765) (lf 12148121765)) (node (lf 126458200129735) (lf 7822320307239519846454) (lf 126458200129735) (lf 126458200129735)) (node (lf 15101305045) (lf 1071965573368102982) (lf 15101305045) (lf 15101305045))) (node (node (lf 2885804043) (lf 3293449) (lf 2885804043) (lf 2885804043)) (node (lf 7449468943) (lf 139649520484396) (lf 7449468943) (lf 7449468943)) (node (lf 59928551661581) (lf 972852294557827080) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241445) (lf 7969876220142187741192) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 3440961) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 7379409283991684235292) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 1130537656418992142) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1135037413930401964) (lf 7674584206371291693076) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10256777044239291965446) (lf 3424627) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107765) (lf 7527055302971760164908) (lf 8389107765) (lf 8389107765)) (node (lf 135804116066455) (lf 1098968479434702884) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511223) (lf 7969885260326791331908) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 4630683653) (lf 9335178535360133824700) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 105562780467216) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852101) (lf 112163608428616) (lf 48933703852101) (lf 48933703852101)) (node (lf 6376054815) (lf 1044953871208480856) (lf 6376054815) (lf 6376054815))) (node (node (lf 80999653353768227677749252) (lf 3211543) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369129474180087824) (lf 136351522422836) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 121510062301325) (lf 738675560435449868) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798663) (lf 7969669056758351577100) (lf 7986798663) (lf 7986798663))) (node (node (lf 14026940559) (lf 3391821) (lf 14026940559) (lf 14026940559)) (node (lf 1107989974287310998) (lf 105563585773596) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327403610181) (lf 1130522263658627092) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144045712696983726) (lf 9076861016248450646038) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 237595) (lf 3416479) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 112161729380396) (lf 4362592287) (lf 4362592287)) (node (lf 12691900407449987498068) (lf 129752774836262) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 140204310421719) (lf 9002983999846767853648) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2617319431) (lf 17114800321) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 105563585773596) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 136353669906516) (lf 114912455614601) (lf 114912455614601)) (node (lf 15101321433) (lf 1130538761970434152) (lf 15101321433) (lf 15101321433))) (node (node (lf 112710479093893) (lf 3227941) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 1572928) (lf 1482805) (lf 1482805)) (node (lf 7449747471) (lf 1130533258238197772) (lf 7449747471) (lf 7449747471)) (node (lf 136904835915977) (lf 6051198666989325418510) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3277145) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 6420241643651337650206) (lf 16711622839) (lf 16711622839)) (node (lf 121510330671253) (lf 1130512368188047382) (lf 121510330671253) (lf 121510330671253)) (node (lf 64329148440629) (lf 8707745998485074772004) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8117414155484147122316) (lf 100065222246416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 100067235512366) (lf 17114325167) (lf 17114325167)) (node (lf 778333) (lf 1130531062167699512) (lf 778333) (lf 778333)) (lf 66528440295513))) (node (node (node (lf 1188959098322862084) (lf 3260675) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739125925) (lf 116558836432926) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 698139315229851656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990891) (lf 7674476113383164837896) (lf 1990891) (lf 1990891))) (node (node (lf 3154370575) (lf 3391797) (lf 3154370575) (lf 3154370575)) (node (lf 134702322573477) (lf 117661971955796) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448785) (lf 1130504671069667342) (lf 5436448785) (lf 5436448785)) (node (lf 1941613) (lf 972855590743490574) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 3195235) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564843) (lf 100066161770526) (lf 1564843) (lf 1564843)) (node (lf 103366625961301253300994070) (lf 882795697320525860) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641205973) (lf 8560262117887677497380) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15100797073) (lf 9150287701274697891856) (lf 15100797073) (lf 15100797073)) (node (lf 112713432342661) (lf 9150548926545760272430) (lf 112713432342661) (lf 112713432342661)) (node (lf 2056403) (lf 1062957274601717828) (lf 2056403) (lf 2056403)) (lf 16712130745)))) (node (node (node (node (lf 1204359) (lf 2072827) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 7527055287578597376016) (lf 15369412773) (lf 15369412773)) (node (lf 126458200121478) (lf 9371846809433940754486) (lf 126458200121478) (lf 126458200121478)) (node (lf 14832803997) (lf 1107994370387132486) (lf 14832803997) (lf 14832803997))) (node (node (lf 11476787339) (lf 3178765) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 112161863598126) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1062934733338279944) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547845) (lf 7969930263337716285448) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 3178821) (lf 44531361898505) (lf 44531361898505)) (node (lf 30239992635415) (lf 7527046286976412385308) (lf 30239992635415) (lf 30239992635415)) (node (lf 12470512451469814947858) (lf 738675560972320788) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 8523735147) (lf 738672804811276310) (lf 8523735147) (lf 8523735147))) (node (node (lf 118209782145171) (lf 3162487) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 7822230229749414133804) (lf 12953559221) (lf 12953559221)) (node (lf 9076770979996205891734) (lf 138001057775654) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975031351) (lf 8781587035567761784900) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074084997) (lf 14093884496544365527102) (lf 11074084997) (lf 11074084997)) (node (lf 15637880969) (lf 112159850332176) (lf 15637880969) (lf 15637880969)) (node (lf 48933166948361) (lf 138551887888456) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101321431) (lf 1071975468972752984) (lf 15101321431) (lf 15101321431))) (node (node (lf 95117487743115) (lf 3391773) (lf 95117487743115) (lf 95117487743115)) (node (lf 167130062749712) (lf 109963377180726) (lf 167130062749712) (lf 167130062749712)) (node (lf 130305886822541) (lf 828747552983023628) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577798375) (lf 7674674273965792755724) (lf 16577798375) (lf 16577798375))) (node (node (lf 14026940553) (lf 3457359) (lf 14026940553) (lf 14026940553)) (node (lf 66524279136309) (lf 7822338307344378200092) (lf 66524279136309) (lf 66524279136309)) (node (lf 64327135043605) (lf 1071941933398343700) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896947) (lf 1044925280483065892) (lf 7986896947) (lf 7986896947))) (node (node (lf 1269907) (lf 3539325) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 136350985551916) (lf 8523341879) (lf 8523341879)) (node (lf 136903762043093) (lf 134150821412902) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204310323383) (lf 9076861048134287851600) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4764852231) (lf 16980385985) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 117658213859356) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 9372062998708729348180) (lf 119311039013061) (lf 119311039013061)) (node (lf 1843417) (lf 1130537662727225452) (lf 1843417) (lf 1843417))) (node (node (lf 7526974222789667537028) (lf 3162407) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638464533) (lf 112163608428616) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449862215) (lf 1130537656284774412) (lf 7449862215) (lf 7449862215)) (node (lf 16712016101) (lf 7969669057857863204878) (lf 16712016101) (lf 16712016101))) (node (node (lf 29139004465157) (lf 3440987) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711688377) (lf 94568603549726) (lf 16711688377) (lf 16711688377)) (node (lf 9003002018649834406036) (lf 1130522263792844822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329300533) (lf 7969885242734605287460) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10551960982613777399822) (lf 116557896908816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 7527136368864564609070) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778315) (lf 1130534360702631992) (lf 778315) (lf 778315)) (lf 66528306077753))) (node (node (node (lf 1188989885118226438) (lf 3326211) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 846771849111306380) (lf 139648580960286) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 738675560167014408) (lf 1663051) (lf 1663051)) (node (lf 7852597349) (lf 7674512142180183867400) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365063) (lf 3178809) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 139652204838996) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 1130512367651176462) (lf 53331750395921) (lf 53331750395921)) (node (lf 68726792233005) (lf 7969876223440722624526) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087049461892) (lf 3178857) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466523) (lf 9298077834343338311710) (lf 1466523) (lf 1466523)) (node (lf 122610110881991) (lf 891802894427799588) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461493) (lf 9076861023945032040484) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15101075613) (lf 7084261372214724771856) (lf 15101075613) (lf 15101075613)) (node (lf 117111747289221) (lf 9372062977818008420398) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224371956932425629850) (lf 1098986071620747332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16712114409)))) (node (node (node (node (lf 872488965) (lf 2072701) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 7084360451406527102992) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 9298122883533751631926) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298167940976408625308) (lf 1044949473161969744) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 15944059559947) (lf 3244303) (lf 15944059559947) (lf 15944059559947)) (node (lf 130853629149326) (lf 136351119769646) (lf 130853629149326) (lf 130853629149326)) (node (lf 114912724082829) (lf 1098963530357309448) (lf 114912724082829) (lf 114912724082829)) (node (lf 1892455) (lf 8560262102494514708488) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3293509) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 7822203199355556839452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 1130504671472320532) (lf 16309215443) (lf 16309215443)) (node (lf 13503584176538450182190) (lf 7969732112650693017622) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 118209782145159) (lf 3309943) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058205) (lf 9297978762848117375020) (lf 12685058205) (lf 12685058205)) (node (lf 53332287348821) (lf 138001997414438) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775538391) (lf 8560226107782356140102) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 13221601413) (lf 17114718399) (lf 13221601413) (lf 13221601413)) (node (lf 127555698196616) (lf 136349106503696) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729796874249) (lf 9372081006510169096264) (lf 57729796874249) (lf 57729796874249)) (node (lf 1843297) (lf 1130538760896692312) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835723) (lf 3522845) (lf 112711552835723) (lf 112711552835723)) (node (lf 11289920813158069854226) (lf 1490998) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 8707854109071898132620) (lf 1130512367516958732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781959) (lf 7969930265536739541004) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570207763) (lf 3375445) (lf 5570207763) (lf 5570207763)) (node (lf 1405189058262908980) (lf 9298113862040845713436) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 134704470319301) (lf 1130538756333289492) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 7305739405685070168100) (lf 16443662515) (lf 16443662515))) (node (node (lf 51129237020685) (lf 3473791) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575607) (lf 7084360467899201519662) (lf 12953575607) (lf 12953575607)) (node (lf 123709622493385) (lf 882806692436803640) (lf 123709622493385) (lf 123709622493385)) (node (lf 9372063017957968363702) (lf 9076861061328427384936) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 9597689991) (lf 1144052860462039232) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 139648446742556) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 85221681618958) (lf 119310502109321) (lf 119310502109321)) (node (lf 942181) (lf 1130538762238869612) (lf 942181) (lf 942181))) (node (node (lf 7527046286980976582788) (lf 3309863) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93089501971846011145191444) (lf 136352864600136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322848423588385046542) (lf 1130485979371716622) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1925227) (lf 7305649321597894688782) (lf 1925227) (lf 1925227))) (node (node (lf 10182981059645083369476) (lf 3375457) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1007679) (lf 7084333437505344225310) (lf 1007679) (lf 1007679)) (node (lf 1761367) (lf 1130533258909286422) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 9002902910864219226148) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12819095695) (lf 136349106503696) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 9298023799943902789678) (lf 1613893) (lf 1613893)) (node (lf 1810635) (lf 891820488761327684) (lf 1810635) (lf 1810635)) (lf 13872496543863466033208))) (node (node (node (lf 13490004103) (lf 3482023) (lf 13490004103) (lf 13490004103)) (node (lf 8707709974640019669132) (lf 105564659515436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 882790748243132424) (lf 13758980235) (lf 13758980235)) (node (lf 7315693637) (lf 7674584199774221926408) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 3359035) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 139652339056726) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912724066449) (lf 1130522263255973902) (lf 114912724066449) (lf 114912724066449)) (node (lf 130307900154029) (lf 8560226076996030562318) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650327059) (lf 3309929) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056347) (lf 9371900839435329765406) (lf 2056347) (lf 2056347)) (node (lf 119311441649815) (lf 972867689868099620) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618513076) (lf 1098992666072973350) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 123158188507292) (lf 86871082516496) (lf 123158188507292) (lf 123158188507292)) (node (lf 1026937276696404100) (lf 7527136372163099492404) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8389402717) (lf 936857584546742342) (lf 8389402717) (lf 8389402717)) (lf 136905641238713))))) (node (node (node (node (node (lf 90119) (lf 136904835801273) (lf 90119) (lf 90119)) (node (lf 1315106070263595045) (lf 7379472327789397770256) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 127008023060679) (lf 9372062981116543303732) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389369933) (lf 1130531063107223622) (lf 8389369933) (lf 8389369933))) (node (node (lf 900799099506311300) (lf 3211529) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 1409068) (lf 4228243495) (lf 4228243495)) (node (lf 59928820162629) (lf 1130517864806744072) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906709733) (lf 7969822176946659196936) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206245908614) (lf 3350935) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002839869819446395028) (lf 138555109113976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912656949392) (lf 1071941932995690510) (lf 114912656949392) (lf 114912656949392)) (node (lf 1135037413930598604) (lf 9076861011850404134926) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10256632915856606773254) (lf 3285391) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389140541) (lf 9372080983420424912926) (lf 8389140541) (lf 8389140541)) (node (lf 135804653068487) (lf 1130533259848810532) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 9076734934150581715000) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 16980549869) (lf 2483134469) (lf 2483134469)) (node (lf 1324114369164197927) (lf 9297978747454954586128) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57730333745223) (lf 136352327729216) (lf 57730333745223) (lf 57730333745223)) (node (lf 6510338079) (lf 1130534362313244752) (lf 6510338079) (lf 6510338079))) (node (node (lf 42333143965709) (lf 3195157) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154485265) (lf 112162266251316) (lf 3154485265) (lf 3154485265)) (node (lf 130306155323589) (lf 698139315498287116) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986864231) (lf 7674512144379207122956) (lf 7986864231) (lf 7986864231))) (node (node (lf 114908697059469) (lf 3260743) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287311026) (lf 9150404801462079504412) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 46734814781461) (lf 936833944576983060) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407344877742) (lf 7674728322658879438870) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963870386419851398) (lf 3219847) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 9371846803936382615596) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 138003205521446) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775440087) (lf 9076861042636729712710) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1105927) (lf 17114833121) (lf 1105927) (lf 1105927)) (node (lf 10994736874783114616842) (lf 94568469331996) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 110514274869385) (lf 136353133035596) (lf 110514274869385) (lf 110514274869385)) (node (lf 1585320401457348688) (lf 1099005862830047336) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112710479126669) (lf 3490079) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308953267) (lf 112163071557696) (lf 16308953267) (lf 16308953267)) (node (lf 7449747527) (lf 1044920335097200652) (lf 7449747527) (lf 7449747527)) (node (lf 13282196222757368004680) (lf 8707836057283482812428) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12013723795) (lf 3424599) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 9298275991627431346204) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311307415701) (lf 882790749182656534) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 7674728330355460833316) (lf 2007157) (lf 2007157))) (node (node (lf 10537312397) (lf 94567664025616) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 7822239238048180518958) (lf 12819292319) (lf 12819292319)) (node (lf 1117012018962530504) (lf 1130517868027969592) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 2039929))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 7315234829) (lf 105563719991326) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906121) (lf 1130480481410842632) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990885) (lf 1108019659154571380) (lf 1990885) (lf 1990885))) (node (node (lf 25840603750411) (lf 3244337) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740197) (lf 136353133035596) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 85221680922638) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 9002749776382260445198) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 3514795) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 9150395795362336374814) (lf 1548443) (lf 1548443)) (node (lf 47834326425623) (lf 1130538756467507222) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028069) (lf 8781587017975575740452) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12953313437) (lf 7084252365015470014480) (lf 12953313437) (lf 12953313437)) (node (lf 11953940565910847266820) (lf 112161863598126) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 2056415) (lf 1130522266879852612) (lf 2056415) (lf 2056415)) (lf 136905775554745)))) (node (node (node (node (lf 1138821) (lf 1040507) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 9371720687753653223440) (lf 11611185285) (lf 11611185285)) (node (lf 117661167575174) (lf 109963377180726) (lf 117661167575174) (lf 117661167575174)) (node (lf 15101305037) (lf 1130534361642156102) (lf 15101305037) (lf 15101305037))) (node (node (lf 80396297311661228071944203) (lf 3326217) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 25841409253391) (lf 98967723868206) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 1130522262853320712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443613413) (lf 8560172030501967134728) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140973581) (lf 3506497) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 7822131141761518780444) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 1107970730014720014) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 7674674278363839266836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84023517546408279781031942) (lf 3195253) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094009373) (lf 7895990184446622285868) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571270) (lf 1130537657895387172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440148023) (lf 8560181070686570725444) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 4630814725) (lf 2089087) (lf 4630814725) (lf 4630814725)) (node (lf 12416491657) (lf 7896107262643771342864) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874309) (lf 116561655005256) (lf 57729796874309) (lf 57729796874309)) (node (lf 1040479) (lf 1130531064315183192) (lf 1040479) (lf 1040479))) (node (node (lf 81000833945388945089052676) (lf 3277079) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 167130062766124) (lf 138550545711156) (lf 167130062766124) (lf 167130062766124)) (node (lf 130306155323533) (lf 1130493675819008012) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798631) (lf 7305649320498383061004) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731940489) (lf 3457357) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220161174) (lf 7527172387765978988572) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48933972254741) (lf 1044920335634071572) (lf 48933972254741) (lf 48933972254741)) (node (lf 1990771) (lf 891802890870767652) (lf 1990771) (lf 1990771))) (node (node (lf 253979) (lf 3441021) (lf 253979) (lf 253979)) (node (lf 8523358271) (lf 9150503889449974857772) (lf 8523358271) (lf 8523358271)) (node (lf 12691900403601495457864) (lf 138004547862566) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204310421687) (lf 9076770976141740277840) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4764803079) (lf 17114603713) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 109961632350236) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 138552693194836) (lf 128107668906183) (lf 128107668906183)) (node (lf 15101305041) (lf 1071986464089030764) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552835717) (lf 3260709) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579221) (lf 136352327729216) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449698375) (lf 1071941932861472780) (lf 7449698375) (lf 7449698375)) (node (lf 16712016103) (lf 7674512145478718750734) (lf 16712016103) (lf 16712016103))) (node (node (lf 29139004465171) (lf 3342681) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526453) (lf 7084324430306089467934) (lf 12953526453) (lf 12953526453)) (node (lf 134704470204565) (lf 936833944711200790) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 9002893903664964468772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302559) (lf 105562780467216) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 9150404811357684154414) (lf 17114325151) (lf 17114325151)) (node (lf 761939) (lf 1062950677531951160) (lf 761939) (lf 761939)) (lf 66528440295481))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 1294366) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262138234951729288) (lf 1130484879457419272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 133056612319460) (lf 7969624018563054534664) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 81604190059559036492267526) (lf 3424565) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702322573461) (lf 1736788) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 882790748645785614) (lf 6510223433) (lf 6510223433)) (node (lf 68726792478797) (lf 7674674275065304383502) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 810733704834072708) (lf 3228003) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564827) (lf 7822320294045380313118) (lf 1564827) (lf 1564827)) (node (lf 103367511432038939215151126) (lf 1130511269615927332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641205941) (lf 8707836070477622345764) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15101075615) (lf 9371648630159615164432) (lf 15101075615) (lf 15101075615)) (node (lf 117111478853765) (lf 123156980039726) (lf 117111478853765) (lf 117111478853765)) (node (lf 1728667) (lf 1130533261996294212) (lf 1728667) (lf 1728667)) (lf 136905775456473)))) (node (node (node (node (lf 1204363) (lf 2089211) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 7895990169053459496976) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 116560447045686) (lf 1646665) (lf 1646665)) (node (lf 16980353229) (lf 1130538759688732742) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624270987) (lf 3195149) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 116559910174766) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 1130533257969762312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443547813) (lf 8560226073697495678984) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435957263) (lf 3195205) (lf 5435957263) (lf 5435957263)) (node (lf 65424633258007) (lf 94568469331996) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430150867) (lf 1130493676355878932) (lf 14430150867) (lf 14430150867)) (node (lf 7449960495) (lf 7231862349700968775702) (lf 7449960495) (lf 7449960495))) (node (node (lf 100615985488007) (lf 3211639) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 98967589650476) (lf 12953559213) (lf 12953559213)) (node (lf 9076798002144061472918) (lf 107762541953062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113039213253971786519593014) (lf 8560262135479863541828) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 13221568645) (lf 115457101795695841518534718) (lf 13221568645) (lf 13221568645)) (node (lf 12349374600) (lf 9298113855443775946768) (lf 12349374600) (lf 12349374600)) (node (lf 57729259970569) (lf 139651399532616) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587351) (lf 1130534362850115672) (lf 17114587351) (lf 17114587351))) (node (node (lf 112709673787531) (lf 3440925) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 112162400469046) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 882790748511567884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257863) (lf 7969822179145682452492) (lf 15638257863) (lf 15638257863))) (node (node (lf 936828446616682632) (lf 3244369) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524816023607) (lf 9298077833243826683932) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762974726248130400632852) (lf 1130534358286712852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395719213236274) (lf 1071946878649942052) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 9298276000423524368428) (lf 4228243487) (lf 4228243487)) (node (lf 123709622509769) (lf 138005084799014) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310192311) (lf 9003083079038570184784) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617434119) (lf 16711950529) (lf 2617434119) (lf 2617434119)) (node (lf 3020251173) (lf 1277980) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035269) (lf 9372081013107238862932) (lf 128107132035269) (lf 128107132035269)) (node (lf 1843409) (lf 1108015258624950299) (lf 1843409) (lf 1843409))) (node (node (lf 7527046280383705464964) (lf 3211559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 116561655005256) (lf 64325255864357) (lf 64325255864357)) (node (lf 6375923727) (lf 1107970729880502284) (lf 6375923727) (lf 6375923727)) (node (lf 15638241481) (lf 738668406764765198) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 3473755) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116998273120780468) (lf 9150359766565317345310) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9002984002601856041108) (lf 1044920335768289302) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329169461) (lf 8560181053094384680996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546511) (lf 117657408552976) (lf 10671546511) (lf 10671546511)) (node (lf 1581247) (lf 7822284274044454305838) (lf 1581247) (lf 1581247)) (node (lf 104576584825608356753915930) (lf 1130537659237564472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528305946681))) (node (node (node (lf 1188989885118226436) (lf 3350935) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1062952877763674276) (lf 95669054717996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 630859) (lf 85221278269448) (lf 630859) (lf 630859)) (node (lf 7047258181) (lf 675614713446580232) (lf 7047258181) (lf 7047258181))) (node (node (lf 96216999387271) (lf 3211577) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025317) (lf 1753174) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750363153) (lf 936833944174329870) (lf 53331750363153) (lf 53331750363153)) (node (lf 13429720636300764741676) (lf 7674737325460087685134) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822230220957683957892) (lf 3211625) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056371) (lf 116558836432926) (lf 2056371) (lf 2056371)) (node (lf 135804653084887) (lf 1130512369127571492) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664330421) (lf 1044943972181000230) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15101075601) (lf 7379409277394614468624) (lf 15101075601) (lf 15101075601)) (node (lf 1026937276964864197) (lf 7379517383576880857140) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810525) (lf 1130537660042870852) (lf 1810525) (lf 1810525)) (lf 16712114393)))) (node (node (node (node (lf 1409359877) (lf 14020088513050675347548) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 7379508356586416799760) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 136351656640566) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826911) (lf 1130531063778312272) (lf 1826911) (lf 1826911))) (node (node (lf 24740957888523) (lf 3293455) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 138550143057966) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 1130537656016338952) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944167) (lf 9076861008551869251592) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435957257) (lf 3342661) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407855638) (lf 95667980976156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 882790749048438804) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 8560027923010472411158) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 819742003734659206) (lf 3342711) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091061) (lf 9371765739143089799212) (lf 16980091061) (lf 16980091061)) (node (lf 66526426882133) (lf 114359611818022) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775538359) (lf 8781587036667273412678) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 11074183301) (lf 140204310388959) (lf 11074183301) (lf 11074183301)) (node (lf 15570763912) (lf 139647641436176) (lf 15570763912) (lf 15570763912)) (node (lf 57730333745161) (lf 116561923440716) (lf 57730333745161) (lf 57730333745161)) (node (lf 53332555800657) (lf 1062977065811017832) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 86321394720901) (lf 3359007) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282405043) (lf 136351656640566) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 936833944040112140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1108016365787996358) (lf 8707800028486463782924) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 82814444134824463330082835) (lf 3391829) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1405189058732695606) (lf 9371900838335818137628) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 117112149942421) (lf 1130493676490096662) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 7674674287159932289060) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164980977407000588) (lf 3506559) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 98967723868206) (lf 12953575599) (lf 12953575599)) (node (lf 136904298930389) (lf 1130511270958104632) (lf 136904298930389) (lf 136904298930389)) (node (lf 9372063017957968232630) (lf 9076870070726705397868) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 10134560903) (lf 139654889996480) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 94568603549726) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 129752774959212) (lf 128106595131529) (lf 128106595131529)) (node (lf 942187) (lf 1099009161364930670) (lf 942187) (lf 942187))) (node (node (lf 1171471) (lf 3326247) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 139651399532616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920481182422974478) (lf 738668406630473742) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 7449976939) (lf 7674584203072756809742) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981059645553156100) (lf 3408225) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 94905178124558540946620442) (lf 7822203200455068467230) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106587207) (lf 1071941933532561430) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641320629) (lf 9076689887159191650340) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14966579343) (lf 138548129792016) (lf 14966579343) (lf 14966579343)) (node (lf 46734412161093) (lf 7822320302841473335342) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056413) (lf 1130512371275055172) (lf 2056413) (lf 2056413)) (lf 13872496543862660726840))) (node (node (node (lf 9731907717) (lf 3514795) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763625100) (lf 109962706092076) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772246155) (lf 1130511267736879112) (lf 15772246155) (lf 15772246155)) (node (lf 7315693605) (lf 891787497707978760) (lf 7315693605) (lf 7315693605))) (node (node (lf 6420178585566483398790) (lf 3391803) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 1835104) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556881) (lf 1044920335231418382) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104127590605) (lf 9002947934765865107470) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47830836371475) (lf 3342697) (lf 47830836371475) (lf 47830836371475)) (node (lf 9224227824150015983770) (lf 9371909846634584522782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804250415255) (lf 1130522264732368932) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298276040563618382004) (lf 1108015258624950310) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 123158188507280) (lf 9150296708473952649232) (lf 123158188507280) (lf 123158188507280)) (node (lf 1026937276964839556) (lf 9371810779537410097204) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6510321693) (lf 1130517868967493702) (lf 6510321693) (lf 6510321693)) (lf 136905641107641))))))
set_option maxRecDepth 524288 in
private def p47004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x454639c87e70f81453e09d830f045645360c588db2297261c457514980ca1042185c21302da0c1e1858363060d451e31c8592973315ec206478588ae1a2c36d41a7870e0e041c18b988347069c00a81a28eff05040b747118f0a199c3bf470d8e22199438651458d461b1a8a1c8d501ca08a28a0c699044144fe1908238a27b14fc2fa513b8122034a89cc7390ef944de39c86950ef944ce0c8814706120d5a7d8c3c506493e167c291331f623ea289ac141034144ce7c28f829f631f5c7d85131920e25fa134c02704d208227c2cf851f5a1f547c04f858fb21f4c7c2512f8e72446a896c14102e944ae0b58304a253024407f51278122035a892c1412247024400c5121902e205442e47c38e721e023dfc7bf0cd61f0a822c3bf2089447e081824b012209f2479c9a311e544763c7878b1585446e35c88390f79446613b827f0496035288bc09101a944560db81b101a9444e28c8744931f269c4c7511181220402887c24b003143c68788074a21b0c44115510b85021c9a884c05b0809441e15f837ea20b0d9c1bc82749eef01340278f76a2071ca444250ef884a43ba880c0711197232c87fc9a7110d43f64bc88e79332239a87dc6c521f308a487bc72912e943d64d288e2a1df438c8778070a1e701c4878c92121df2694442509f802a427a876c43d0846320a875c249053125064d18940a1d31174873c03707f9439633788190e7e17d2871c8d5124208ac3c784049357116c36d4879935621e4870c95f0c8926861c283d490f721ec4d050df8bfa207a86ec9a51241436e2f085f30971436602f8086a1af0a6439350d593ae27340c289c4a1a71acc36d50cb9032432a868c677085e0f92867c89911994336124837ea1971cec2fa50c985aa19e4863c02b0415431633b84330d8d430e19e88d5134a23d2860c14102e112461e5810681bb11dc2fd849081b3036400780dca17f18441f584b8a17b06bc1db80ed03a942ee3b987610cdd42e6407878b106142de1c886f51045125e4b28967121d124e24985d1092d40be40a86130ed220b2461c56f205e230a0bcc1ad0c8a14c40e0417382e600440bc50b580820fe2435c00b10d621a2859c6e7090141060339040a163191c41a90af936e25724a5c001129541062c69040a15b0f3442150ab8d160fda854c69f0d91429e33c820890df1c9c370827c8a9715ec209453d8a7a152c2fa486791ea23e4433886f132a25ec852c7990cba1b1a851c1d72143068484fc017020141960009064a13b0b1c1bf509b8c2212f284cc44b212f1adc2095095857e0c9a849c1d7212603fa7d9c04102e93e1e7d98f811f061f347c34fb3a12a3ea43e88fb2a12b1f643e78faea127005c0d05091934a25d2847c65503fd40c60d89030a11b05040d24843902e210a845c98711f142260218018a10f145c2fa464f8c9e12942825085888a41ba4c8c9a7114d21ce4398990a107342468385f4a10341dc4bb507f8d32010c1fd507d92b6247283dc6bb082941e60eb819f002e03fa83bc9a7119541d60eb8104a0e715f4224840ea0e3112c837c6b7082141b62be8449082541ae2978ad6a0d3050c1bf506782823f6601f82ff02e9234e0eb8fd890ef21dc4694099836e0262832c6770d8e418e81283e6929716bc4a583e6a0c3261c4a6505f812e0402818c5f506d2073245fd031117d417617686970e7a1e0a82dc20f0031416600b81a8a093412445f50578e260a7a82ac4dd20a721f44624883910622fa828c6930e15207e406881e9fb3040400b819e926b3f6449a504f8dc21c8a826c147033d412e0a0819ea09326e44ae504782d2058c00c504584920a7a821c6110aa5410635e8414a07f17f452d460f8c1e13ec25c503d8a2e156281dc9191133266444c4931937224c248dc15d123622a64c388a8930726644c15039934e245a4a2c9b9128940de45a895e90fb21f449a4883910640d64ae8646a0673f444af5031937226a2817c87b128d40b653a8ad303ce2972815c91d12b62342814c617097d409e1cb90029297245c4d3894aa04b245c4d38976a04706cc0db81008fc31f8418887daa0431d441c68820a03f1b8438449af91de268c4d7501d8d7240443de501b8d721c8a80cc2490535405e35a86daa02b0924381821104ed404e344877d0cd61b6a808c66b0cda1c8a807c6630cca1c8a806c87f1365402e04d86ed2005402635c87bca00f05b41fa855aa00b26dc4d44ffb87163fea151c32f06e60a8a801c24904f5400646a89a512293ffe51882ab17493ff640a83a30e0a20b27eec80d1fb93fee406860b0ea220827fccfe107a93fde48588b5935a22d27fac20d073609d2476c9ad11d93fce24e85f49fe3167c28885369fdf14442b74fed87ea00627f5c14d0e8e15527f4c06708213f9e15f8fe584920e6c1bf4fe3835a182c0e04fe19fa2242a7efc0ed13ed3f76305882092231a541fe472b91921ca64d288d4820f1ca4334872a820b04140098106910322044884fdb901e18bc41a496b90ce25ac3304fd9931626f27ebc3cd077e216a7eac14100313f4e28b85549fa326b44d54fcf92123f364dc88be9f9726fc463c967118d26de4dc89b69f93026c13d4fc7873609da45dc9b71372242243fc87f11753f1631186469f8706b42ff83850381192e0d78627075a074a324c47b096d173632585cd0c91) (q (ReplayFast.packedGroup 6 0x1c2219dc2cd0675475e7a990e31e62013c03b8659111a256c46e822905024812871cf650cfa3d1c8428f650cfa3d1c32c8f53009e475c35a8f311ed643c48f1845b00e222144d290e315b9475e0278f650cfa3d1c33d8f690cb248747b08077111e241c49591c31ed61ce444791d71119487602791e308b61514038888f120e24ac202855d0b8d486e2ae8414a433241c4cf496d934e25b4330521792b62672439c873123926564d28994a42b42147a347c3910e01ba3c9c54f05f21e0238bcf630f261f0c38b521390063cfa3e1c7c30d6e1b6420852118fea3da23e1c7c31ed63cc402686af241f01d4446895b11ba08a4905c2810d6e481614592071ecd4436357910c91f71b84385407780ea000403b47c3a3d23d8435b8f31009a01d4443888d134e256c48b88fb0f863cfc8fa91f88f87481490586b70d0e0cf416687c31e8e483622286daa4171adc34387d71ed247bc36d8525088a3d1c904c02307cd481e3708726a3fb10148e5855d23a30c340d247179ec61c5c7a9804f10023d8403a888f120e24ac8e191f08e2f1c5c7b151cf84aa1c2a38bcb011ea6013c3e38f310d6247448e58229061a1c5c8f190f10d6a473c8fe47178d62013c8e8822905021f1c0388887111e22144d38907134a25b449590e31ed61ad48ea866d0e5e198438b91dca3a3013c8e85197a32e1c1a901c57f211947be39c88270ef51e4e7b18f650f2647a47b08f31009a47bc79f8075100647de44389a7122e47dc83784451e8e008c1f383e5232a14bc8fa8525091a3da47868f6b1d620be418d8039225a3c6a8fec28b1ecd47de0268887111a269c4ad891711ba08ac3578f6b20de11147a391f580460f9c8ca852f0f863da417c8f0ca3df01348f48f610d6e01d4443888d134e256c48b88dd23de47dc18783111e363dac2c691f4a3ef08ac35791f18fd23daa8f7d1ef23d23d840268075110e269c48b888d12b6237490188fb23e23c6c8fb83111ed616348fe51f7809a08ac19e8c110d5e0b342228f6b0f863d1a8f8d1e91ec2013403a8887134e245c446895b11ba480c44289a5115623ec187833d059a47c28f7d1e91ec2013403a8887134e245c446895b11ba480c47d830d04560cf435782cd1ed647dc56e87c323dd480e02687c70fa23dac9019205861a0c3c8fe858d1e35480e11582250d560a047b392019072041a8ffc25106fd47f635b84130f82111439c8f4723e63da28fdc337157947e67a38445082143fe87f8916a3ef1adc3d591f58fca104c7b484451e8e47ce0119194a3e3012c7b091f11e8e008c1f383e50f861494297848d1ed63c3475885650072062c09c81c702ed47c62228adc8f87008c1f391950a4a3da434487c2a3df11147a351ed8d5e0c6c11551e98d6e472622784108f273d947a991c91ec6013c8f18071111a256c46e8793061a472c79851e1808247828eec7271ecd472e358822a8f2747a43e3804f23c601c4447890712561e4c78d91731ed61ad48e58f308f2747743c98f30a3bb22344ad88dd0afe3cc40d186b104520a248ee51eb90723d9a8f4c8011601479e0c3800b039e022407481091dbd478e00d8023003e478a3c9cf6b0d62221c447888d134e241c4ad896d12562374202822b04521e4c14086610dba1b7c7b391e58d661c9a8f1cf0d1e8e151c34591e188b60ff28efc30f23b547760eb8edea3b708ac8e8d1d111a947661448228a3af241c4ad892b11ba3cc48eac6b104561014186855d0f81474e1408108a3971ac4443888f111a269c483895b12da24ac46e84050452157414091cb0f8143c67a98f61009e3dac87891c2a3a326944428074a39f20e4358911b0f7e19b42ae8725080a0a048e6c929235a08a28e4cf531e621ac47b0804f00ea223c446890712b624ac46e91c3080a08ac1148f6b0aba0c34140828b2391472e336872f0e4e198436f8f66a3933d9c8e3c839234947160e380392181470e3568561080947063608238a37f04ec0c35179a2f2237a8dec30f0faa0b648619152a377003434a854507f946e62a38170a36f1f1c2bf91b58caa17228d9cf690a6a3c328d8c549235f0be40ba51ad92b623728d5c41d0d8946a6115917b04520c347b5828123471ae441c91a32235469e33986c6a34b1ae43e291a38cda1cb28d0c5790ae617d28cfd0dd12e9000e79880671ea61ac40318edf0006000414491630452073c46f8907125610142ae8561034646761908f6a83b7007c786814100463d1c8bb801b1af635e408581c702e214fc2a683eb01aa024c2fa858b03b5466e1458228a3331c248cbc66d0ef54656340852d07cd464e0898edf03ae439a8c8cedf231f075c0d1518d85b205728c5c8390f7d439e085811321cd46260e7888b00e601d407191770216439e8888ede8b2f111c87345958b2a178c2cb51878a2e164a8c2c7390d2a19ba8c1c52f07cd460634a854521d145fe01c917d838e445a8bdc31b22a545e6483897f0d8545de010801d1d6145d62028189124f452c49351738d5a15ac20241db83b644d28b8d145009e45be4be916d80e645ae4ad888c865b1af4030841286570cac1b5832ca2d300c40919126a2cf0144045800aa2cb0c4411590f70d91458e144822901de458646c915f933222728aec57d0825456e008800d033d456600681a0a2af08a48aad10300e5454e35280570455) (ReplayFast.packedGroup 6 0x3cfc798810b0aba2c048738f6b0d62016c3eb8f690e721f043dd830d1072472c7b388df120e24ac26c922b1dbd4286358805b0216003c00880311d62043c76f81d701fe067c8508281061a46b4494525580b2042c79886b1061e48d48e58f6b11ae237c4d38907122e229c49584050aba158c7b084670fde171c0438525003600dc01980311e8e3c3475883e30276029c0ac455b83b639f47b1855b23e31adc229841093b31eac195455b9ec6276440191f08aaf155c2ed855aa3e33d4c7988f3f10023d848f890e780b6439a929c6b124670c3c91952498f5616524eccf6303b639f411a89d8a33b15742b0919d0349482e1338f64a2ab45f42024fd7a396443418691551ed527667a989d90ce23cfc798920b0da2119c22f80851ec23d1c4ee867d0d021f447b28f691ed6209c39c866f0dc21b947b3828b13923f5c14d520ba4923c6c798920b24a927667a989d924a6496478d51ada35a08b292dc5eb0bca163a92cceb11e7e3cc402d92550da2119c22f86d7010a3d847a389dd0fae1f447b48f6b0e72496448e891512b6269446e892123a9496601483e507ce123429291ef1ec9495675889d124aa495e0948edea4ab1ac402d8289011608a48b188d711be073c4d3890710d224ac202855d226a06847868139004a002a929d2491ea548ce9198404a4a33ec41e2924f86e60a62926c48d2497099c540524980b23cfc79886b1061e08ac46f8907125610142ae85631ec2119c8da49d993b23d4a91cc229056643d687a88d493b33cc4358805b00623cfc90586d108ce117c36b80851ec23d1c4ee87d10fae3dac7b4873913b2472c114830d0516485688d8f6693b31ce44ee86b100b6235c46f89a7120e245c49584050aba168c2cf87bb13b227541f383e11072211c01684831ece1df478684d902d6445c76f520b825e27428fbc031025e021a38bc02d0a5e04ec1f3818b122a12ce4d288aa83b73d8c38b81db096647dc32c8f31009a01cc446895b11ba08a49058f650cfa485282cc1d720b203fa91bc659133b0c3c11541db83b6200c79f92371ec23d4c259865d0cb249247b5899d247149263f481daa46f076c25986710ff63da433d86811eca3d1c22d9249225300f489452179252485c3cc522b83ae428290ec5470a9248747a351f9869e07e28c9c57f0642068a179c2f305d20dfa873d1c322fa44320edcf530966076c79f8f3102323ac40898edf0122013c3388659021648dc0398023003e48ac7a38f0d1eca19ec8738f691ed61ce43c941db821612cc7a981131dbe046475891931ec2197432c899d1ed6076c798499d809e470c2b087d1125224844ad89a5133a22143cc8073061a0c4c00f8f1b1e1a075c82551938122013c32c91e300e648dc79850e382164882259c4b31ea647dc8718f1b009647e403950e38232464c75844b3a1c61fa4259524982323ac2923c6df0ded491617c8172a487071c06a52418aba1efa91fc13b0315483e0e79110a1c7042c871804b0092046478d8edf24623ac28aec6b722b9438e8718f53241e47de35b91f6a2bb113c8ae523d821648c291dc1d7020148e60898edea41f01cc8718f5323f3221c8f489a7122e1adc7b0920f23f148de446895b11ba489a850c4050aba428291ac31b22e648ce8e5917da35a24a2873c6ad246624a44ad88dd239608a4186831b050241e478d50e3a1c612ce7b5804f021635ec6bc811302323b7c7588091246624844d28885246a006c011801f1e8e3c348be8019096612840a285f503be439a91ac04f00e548ce8b98f1b2463075c888522f922e269c909c88700e546ce343803d088a44a625a83faa1c744a47a9854b1ec246cc91581191d62044c76f810b1af635e487192131e8d48b60258072a45704647588023003e3d1c78684b522f948a625984a10be94836345920ca36744a47a986b5236647de01191f88b0316042fa51b3a2523d4c2a58f611e6201347b2918923ee01ca8c4c06b046d44a679891291ec20134085811302323b7c75881db24523cfa0edc1191d62044c76f810b03b61ac402692210502455a8aac57f034944a679891e30d6201340858113023246cc76f8eb11e7e45548e58229061e0a0478d81d72251076e002918903b63c6a8c4c6b1009a0c3c2b1818b22ea22bc4c3918883b7007c7869177038e008c7a3801b03b6430456e854f0fae3da2914d21f0d62013491082810452237c483892b080a158c4698f1aa4430244081521f8d620c3419091cb1e36237c2b18907125610128d9c1191d62044c76f80910d62013435a810b1af635e48f1921f1e8e48848d99227845248961408102a367046475888d711be269c483891712560f941f38405090615748be91512365488e29a8f68a443013418691552395487e345845b007a0fec1fe84b3094214e42fa85770c9b19342e45213a41e245c4d3888700e6012c8208f1aa41f008c08c8eb107ca0f9c241852f22fa3c32871c68b088a438a2a5c6b5089e152a8bec0390216044c8be8edea3b7071c01c80d4a1c7024401e83fb07fa006425984a10a3617d40ef81008e2f3d8c38b865921c6483c7b58f312426013418891daa43b1a047b4520f8fd2438a8ebc79b0cdd43c602791c2a1c7196487190f11e62013490750f18cb23d4c02791d70d661ad47988f6721e2478c038888d12b623748cd5205904e))) (q (ReplayFast.packedGroup 6 0x453e02b914ea4ef18442aa527380123d8c35b8003082e08dc936c0610821499e23d866ea423105c20851f5882e2e62858c0090006105c8378f62932f1894858494f8b4e2bc23cbc6a70dbe01d63cc896d132d00267b18f5300ea011c3cb87c7129e39f402f805d1e363cc476f86b100123cfc40387f10ffa3d847b58f690ac60c6c39887991336261c46d8289045900264a78e7d23ea00247b051f580ea253c73e8f3100be3c6c1878f530d621e5c3e380471ec61fbc3fd8f6b1ed215ac39887991336261c46d855a929f1e5c03a80471ea6000c7b18429083e3d847a388070fde1fec8c48f3f1ed63da478691f51e611e5e4a78e7d0f2e08d47b147979ea601d44a78e7d00ba3b7c7b192730f2d002603a8f3100be3c6c0068f530006105c7b1841b1e8e1a2c1fd83fd09060022905c3d103f11e5e03a894f1cfa3cc402f8f1b1e7e0c3c7a986b100ba3b7c0238f630ab6237c483899f24223dac26c8f6724161a248078f69105e1cc43e58796a42301d47a9894f1cfa017476f920b09b23d9c41c900ea417000c20b86db1ec5253e03a8f5300063d8c214841f1ec23d1c8c48f0d129e1acc35a8f311ece3dac8a68f1b00c6136476f51f585b21f2c29c494f929e3d4a4c0d20b1d6122764d3898080eb3d4c0018f6300ea47d4403889ca3eb01d47a991f51ec23d8c79f87c71e62016c35892671ed61584188910d11be241c4cf87990e624842933c7e91ec547d603a88011ec5430e34085350eb114e618890c3221901d67a980031ec601d429c889d9ec210a411a8e7c9137269444d45399ec608d429c464d84ce19f424692468a7339f47b18003083e3d1c8c48f0d24ce3cc435a8f6b229a3c6c34e804f0d663d9c145822911b2266444e868b082e14e401e8eb1023219340e781d71dbe022c077464d8006105c73e841f1e8e3d8c34592671e62462478686b51ed6453478d8539002219a46bd8d79034215cc4d5800f0a820fd4240864c8a7335ec6bc83fb07fa184429c864d09423ac408c91f4a29b013c09d914ca4cf253c73e51f58d62013c6bd8d7907f60ff430885390c9a128424f8eb11eca099c8fa8edf0512476492ed0f5056147d60eb91f511aa269447180972447042414082b08c9b468432685f4a3eb1ac48e58229061a0a040cf918d802e04228a6c31b0ad645348e5494f8006107c7a38f630d1616b620b86da80131494358805b061e158c2ad914f11ae237c46a88db1e1a269c48389a5130e153c44b894f11ea22bc7b4818b031a1f5c0028009039e16b419f863d07a207fc0fe810b025e06e40578eb080eb01d47a945c78a8a171a8c4c68b231901d679886b100b6000c20b8f63231239f403a926d0cc6199434586871e8e3d949338edf0512497411488d7134e245c8fa92231e1a050401980190112458c0e784d920963d9c8078727079249d61278298a4471a2c7a38671244600b41f451f5891a47d24c9c8df0eb2241c4c9526d8006105c7b1926724d949ce359925ea4e304a48504fd780b63f5a933d1891cfa01d400184170252021c007923a914f04a40434075a31239f47988f3f0d62016c00184171ec63c6c187855b11ae236c4d38987112e229c45792670d161a1c7a38f6500ea3c34850810b02523b7c93791630012100c0c7526f821647dc75880e90052099c24680b080eb1a247b4868b1e8e488c0168074a4cf3cc402d8f3f1e36462473e86b10006105c7b192671ed615ac8a78f0d214204a4936cedf09b2434c7b352678006105c80b8f62a4bb043c8fad1f71d61478601b8086a31b151c8f049ab8caa172a47ec9b911fa0d7a0edc68b135501d609d918c80073d8c0ed80470006019c03080651e623c6c73e8edf24ce01d43e388070fe21ff47b08f6b1ed20c6c35785650e621e644cd899f130e241c46d888b116208b40c5818d000a03840374075a4ce019476f80611cfa019c78d8f31008e01d47b0811324ba01dc18d8887111a3dac4d3895b122e23748ec865923ea49ae9068f4680eb113c35b811300ea22344ad88dd23b21abc5cc8f6aa4cf019476f80611cfa019c0239266a4d31b5433752679e623cfc78d9265861e4972906c6b724194976089828900ee48ce88182248007076c7b19233046a000a90bc31b242d487690e90e91e8d000e7b181db2466200c00151d58a6216ba001cf6303b647540318edf1ea63cc43588e7d2466011c92e8f6100c63b7c02381130006496292ed25d1ea5498e446895b11ba47628eacf1b1ea63cc43588e7d2466011c006801523aa3d842b1840512422694442807300ee001400f9177021645d478681cf038e47e40b75261880a24844d2888500e547560238f531cfa3cc48ea8f1aa3bb1ce43dd51d5a3c61ac491a80731ed6223c44686b5120e256c49588dd04524754140866d05164772911c68b0d12488c7a3525f89b23d9a919cf53046e3cc43588f3f00be3c6c023925f1ec2158c919525f80ba017c2338f311e7e3c6c1878edf156a0a249288a92a4a7158c929525da3c61ac492cc28922ad495634388faa457044c03751f18cda1c9a8d6c6810a6a0f9a2adc30f2395076e7b181db1cfa47c42ad50a18066021a2adc55b03b639f47b182351ea63cfc92a8f1b02163cc4850808708ce1b643688f310d62016c08591ad080a24a44ad88dd239608a41868281051241e476f51ad9ec2) (q (ReplayFast.packedGroup 6 0x3d4c47a8f61084e49e411680330d46017c0a0919d080a24844d289490b5e14941a98174a2ab3cc40018f5311ea3d8421386a31e7e470478d856322aa4a9a8e0cf3f1ea623d47b08003084e3cc48738f6b24f208b4351805f028246444d28975252e4a428c8c8d5124247f27ebc6a30d9123d61168f531fae105c001841d1e8e151c47a89aaa23704e400c48f591ea201479f48f580061a8c7eb8417083a3d1c2a390b524f246047b490e90d223cc488d8f1b00660c3c95388d5134a23d419e82cd02ea1fac09c91c11ed5446e019805f010e05048608019018e186423e84bc9faf3f5c580505985522a727ebcf311fae3cfc90b90591e353f5e493927900061a8c3638975134a23549538f1b00be05047eb4927a4f2000c3388677243908b60018f531e1a251c798822d084e46443e387cd0fa63dac7b487390e3a000c21386a3061a0c8478d8563247e249c202471d8006446c7b3865b8d460a2c95982290cb6237c483892b1312101494f871ca32346440018f53045a109c79889470d46479c90acf1b0ac647ae90a8404a3cf495c7b583210006109c35191e712b624a4202855d0f7e47ac87cd0a9051643e292bc003084e1a8c8e192159252256c8f3c97d0d9146467a9822d128e3c348c891b78fda3daa8c8c003084e15848e18921134a25242d785310ff23da2116cf31128e3d4c0018f61045a105c20e8f472322000c93c91811ed21f247b587c71e1a46dc78d813b23ce0c348a988db130e22bc0c5855d2369479e00186a3242a235446d89a5130e238c45791e71e1a04ec93c925f02160acc1e8835725463d9c26c9256a547460441c911b0f7e199c3a090e9061216c41cf885ca4bf49e401b808700ba3b7c951925ea53f157494f52a3a4f220e488d87bf0cce157487481890b62073c1ed81fea42b08a48f3c2810516468c7b348b18e6215ac18d88b0a323000c93c8f611ea608b420e8f4723023da433a84171e621a8c8f39279006e01748c88086a3cf3b7c1449179045146460949278845b251c7b08f311e1a3d4c8c891e7045a3c6a8d5c00f020546a635c92a2845b1f1c00186a3045a3da433a818da5663d9c0c6890711be46a20c6c0030d460632116d2351ed604ec00186a324f2460439c8f470cee00b4116830d25664852116c0030cee1a8c11691aaa3cf1f1c7b080030d46479c7b486750f923dac190857f0f7e20e47b392b3851643ea955d0f70d89479e93c8f6100061a8c8c08f470cee479c912c4051252256c4be86c4a3cf1f1c00186a30aba479c8e58229061a1e3c14592b31ed5479e93c8f6123023d1c00186a311be241c4bf92aaa323251c7988f0d23223d4a116c0030d4649e44bb8975134e269443488ab11aa002c0c3822d01ce0a048f3805d1dbd46468c88f60a42f000c35187f30ffe3dac7b487310ad6485c8b95191a4f2000c35190591e3604ec91a8f6b0fe62b7403e845d010a3d1c4ee8677005a45144bb8975134e269443488d52286002c1148edf0112489282cc0030d4641647b48675228a25d44d288d5124208ac1148405061a0a242ae9190a0b349e402f80030d461ffc8c08add1e8e021433b89dd228a25d44d288d51242450c1158229080a3b7c18682810aba416295ec63721594aee16c8aaaa43300b48629025255d470639883130ad622c60c58799243222c24a3d1c10005149e016897712ea269c4d2891712420f941f384050a66149c31484770bae251c2b752b98f9e443495bd0f70d8d428e02f812921454ad62ae840497331af45cc52b3a3d61efa49fc95f135a24fa3c9c7e70f254ac6413877ca55f19dc8c152ad804601ca852c31b214944f62a6913ca557000c954c6770d89171e3ff85c6a54f1a944ce52a58d72481a951c8390f754a860868070a53f20bc3df529d8d1e47ba852c6a50456237c483897f133e429294dc0030f8e1f4c7b4873922361ef47b3882f0d3e1c7432d86c4a533071c0b752978cea1f4c8a25295803e01ca949c56308094a463f18f68a51f019c20949558d76104a4a3c94713462552946c6a523b14a2e04985f4a513019420a52878cee1a7c3625285823201c2941c6750f9245123c9c7390d2a1e4a940c6e110721c8a93fc6e30be949e600192738d8208ea935c57b082947d63709131904e1c1a7f4d131111d3d8e0398e7d911e241c0c6c97f0d89002633986c48007002400184171ec61adc7f48f3100ae49cc7b1818d0fe23dac357831b0ffa3da439887c7100e3d842b287991336261c46d822a831b3d8c00486b70006105c0c6926d1cf906367b180090d6e000c20b818d1fd1161e881806c831b06347988f630012000c18d8f6b23ea3d8421a926a8b03161c2c0488d911a0ac44ad88e8a3c7237c330890712e54576033915c8a7714ec2fa50b18d6e48420c6cf6300121adc001841724f23dac8588f61031a3fa67f48f1a831b3cc402686af0456236c4c388af11aa269444280090aca06340c581cf000a01b4085811302323b7c7588065222142c6798804d24f23dac357822b11aa26944428f630012478c85880651dbe49f6089806ca4f3000c20b8f6300121adc798804d24f63c6c85880651dbe0a2411288d511b626944c38885115e49e293dc0670b1a104a93cc0031e6201347b180090d6e105c85880651dbe044c03680050316157420651f59ec6002435b91f50005) (ReplayFast.packedGroup 6 0x37627580dc92a3184480341c1835a07020eac1af03a920964068824838706b40e141c5835a07120dfc1ad037d074e0d781d283a306bc0e84837901e20da419c80f106520c64078830927720348104821901a2082411c80d104520d64078834927310cc8c849138fc64a7245ec9131179228e48988a2920f259c4b24875920e21d2447c907111d23864ad88e090e3256c438492992b624a244fc95b113d21b64c5886c925f262c49748a19316228239bc9a30e6d04fe4d1813e91df268c47748eb935a23aa448c9ad112124b64d6892c91ff26e447f4937930e266a123c999048d24164cc8936857b269c15e4897934e225a432c9a510c91cde4c687368cc325cc330490392e21982480c96f0cc1175e4ab85d691ff25442eb48eb92a6175a28ac93b0a29238649c851486bf24141af48a592020d7a449c90306bd224647f835e857b23ac15e424791c2091a09fc8a5027d023e448808e90db224c047400b90da002a432c865001521c6438800a90eb21d40054f0d904e1a3c8cc4edf8cda1c22758c6bb081935ee02d91ca9af310a4878499f9032444a134c67f04d1262631890bc9303019c839495980ce41b20a5c1b502951d1640c8744839b06c40e646eb90361baa0f1c1b303c520b640a882c929b0e4c7ee494b8d7a49ea47cc6171ff9237e02a805b1dad235625483fa831b0dcc1b683268007000c7a9818d00b63cc213cc2cd0efd062609490748007062413c80030f8e23e47b0857d2369000e13c92790312017c0018f310d4a103c208857d0b06162433186bb1ec23d9c4a58f3f11aa3b7c46f8f4708662b7490c834d1e1a00cc0a0904b010e238e078801891bf49e40c4827900be35e46bd80370b2e0fec0438611024617d4758849f1eca08b41338a8691ab49e40c480030d4a017c6bc8d7b00a60a5411488df11aa241c4d2897f11c643147a380370b2e0fec0438611021617d4250849f13020ac24a5c0030d82251e1988238923b10cc90c491790c21da442f4279a4f211447b088f904f23cc247cc18900061f643e687d31e7e3dac7b4858d10cf1af4190915084f3000c352827924f2111c7a3867708a23d8420b818920823dac48b80330282247447c855d1296149429681751ed20b3417c8f3f10ce0cf247cc189028249e401982790006111c7a38677082e017c0d286c720ca25ec292898702ea23e41668345067a3cfa48ec0030cee22aa48bc0030d4a49e42238f4708a23d8420b92191e1922ae35292b7045509e613c8f3084ff05048d74279882e49e42288f61088e3d1c001818920823dac3e683111e7e1a94186867700be09e47868033028242342ae86c712f6261c4a685af0a4a14b44ac4279831241047b5841724f211447b084471e8e000c3e686a5243108b613c836504fd063e223841083133c6c798894700ae063400186a524f208b420b84471e8e19dc0c492ab22a5062678d8f31128e062476f800300ae063493c822d088e3d1c33b8417031e3d84352830d06363dac35e82890452237c483897f13124a6c3634189a4f2000c02b818d045a111c7a38677082e063c7b080610d4a4acc7b381890d7610547b5855d0f9a42920c4c057031a000c93c822d088e3d1c33b84170d4a018448e8f0d0066063c7b086bd082a1b142ae897712ea269c4d28917115623541148281133e04240e7911b0311267e93c8033000619dc00b80911d6200a41f391950a4a25668d78f68923b015c0c69279045a111c7a3818f1ec2000c20b9191123a256c4be89278cee23d635286c4915f175c1af88f512b121a621992ae845b49e402b818d00c208b418d8f6b0d7a1042116c057031a063c7b0919d24f2018400186a522a6237c483897f133e104400186bd1ed61f343cc865d0d85063e93c8057031a018400184511fce3dac18d915311b6261c45791a7045a3b7c0c792711e19063e93c813b031e073c09483db211d08b693c800300ae06347f38f6b0d4a0c6c030845122a6237c483897f234e08b43e48f6923023d1c3e388db130e22bc46b89a7112e21a44938f0d0066428417c91b10a921c4409c8827031e49bc7b2422d845a1b0c0014927a4f2015c0c6845100c204ec8fb89271d61469e93c845100c21574207519da4f215742b2832d1ed5464601692aea2cf071c0b7801701a54556228806122531aec20850918d424adc8bd4fe788a215ec19649ab8d464644848914492931a448944927804a459a490c3c51fcd23d64b389048e3b0b340ba422da4f2000c33a86771ed246047a3418d9ea6000c47a87c7031a3d8421387d90f9a1f4c79f8f6b1ed21ce4798921f0e39063647a87c7045a3d4c001818d082e10747a3854713550636116892711ea1f1c7a98f3112423cfc4a48f1b00061a8c0c65143920e237a4a4d2790066000c02f814123623da43e48f6b0642480a490c92700061a8c4908f1b25564a9a490c92724f2000c351805f028246444d289750d8923d60018f5311ea3d84213822d0d461b04798892115ba11a490a89490006109c93c86a300be05048ce91ea9293000c2138add0d4649e479f90e700fa02147b589dd129225d44d288d522864a9c1158edf1e360c3446949498006109c3519145252e469c3388f691eca153c8f749219e62000c7a988f51ec2109c351915512423c6c2b184051252256c46e800322f646da490d1550006)))) (q (q (ReplayFast.packedGroup 6 0x1f4c33b8ee91dce266c7a98ee4907f000c19682390986196c41f88df1e5d26662b189d691bf0cb420b80030d4a3ccc00187cd0fa6219c2648f5d10833d4c889483f80fa105c22884471e6e1a9478b86a50f8e1f343e990a50e5225d495486c51ea23d3c33886730d7a454439c8f4d068a4ac232dc17b082e196c8398ed71dba015c352899912b61b2c7728ee912ea1ca486e91530452101418682810ac606148d28ee1108220fc3f981e314e1196e03e8417088e3dc476b8edb00ae266433b8ee5212222ac77485c7861a13163f6918a898708e4196807d082e000c26184c50b8e338c66f8ed11dae3b7435288df0cb63b8422e8edb0cee4aa44ba872921ba35ec202830d0f1e42342938ecc8cb71f1c3e687d31dd23b9c1908f530cb63b922e3c003065a08e426184c50b8e3c547974f398b46275a78ac41700061a9478a8f3389923d54852845d0e523d144ba92a89e2b1f1c3e68f15099a13247a54f15a27e219e2648f5e898b105c22884471e2a13147688ee10f9a1f4c77488671dcd3c5678a8f330f9a1f4c79d88671e71131635284c51e2f14cc7a444c58d4a1f343e984c50a6719dc36289750e524292262cf171ea2219c7a744c3847201f420b8f7320e6338c66f8ed11dae3b7435288df0d9626644bb897520721ca486e8d7b0452101418682810506130c262908d034a3b3409c908f1dc2117476d8f19005a3d0c43585330a2221b42eb508f861a3b948e191c71dd141ce7ad8f2f89923cba7b9c07d0106105c22884471ee23b4476b8ee11db61a9433b891d1d9a0504846830d068a22ac0ba852520c93dc679b8f5ba14a1ca48ab4f59838e05ca55dc3130aca2aea7a9c7390fc646a27a5cf5f23163d6a79bc4cd082a1aec79b4f47899a105435d8f709e8319dc3ec88aa9e6b05940a54f1f8cea1f543634f19805241ca196c32d15b53c2e2a383fc928f022c4dc45c789923c621e9c67713350cb64a38ed707a6251c76880030b8e0cb487790bd23123b3476e86b1046a3b64201914e865b423c7718f0b065a1a948c08ee91dce0c6c3e4867522f2454a78ecf5302b93abe01b868b07f5251e4a384cb0b8d251e87880031d5e3c7400185c71e9646044a383d31e3e0144144822909921ca47ab89750cea1b0c3e391b49e3b1a943588f569d5f3cbc2118f34928f3dcc2118f5c8b8f000c2e389471dc243bc2108edc8b8f000c2e390f1046a3d1a2e3c0030b8e0f4c84b8f471e3a3d043459175025e3abc264811700a23d1c797830f0512089446c88e709de444c15886b304aa099c7ac86e10e121b6c4288afea2eb045c78e8f4122fa10848ba8f32a2fb3cbc8bac30f0512273492889c8a12f018484b8238a2e31f643655167a33e1b2a8b2c2c10295458e35a87e523b9458632c83e49edb154c7b2c5eb0971171e7b28061212e171c7a4842f1ed9455e4ba86cb8d96196436451338276009488dc08b10d5444e26684c91eb543e62a78910a1e3018420749ad8f9e26b2877c061212d3abe75784211d6541b631d81e29e833cf42108f409e3b3c742108f189e4311f404c4d779ae635dc2fa4f1f9e3e108c78c400ba296002a151c3c505453a8618783111e4121c643888dc9ae312241f243d380be0f4c00881a5061a06840e790ef20da425c018800300fe35c42648ea1023a27426b8cedd1d5e3cbc08b8d70a1df017c836909707a600dc00184cb1ec935c60458053051235c285ecedd08323b6a836c3d3006200dc00d805f000641b485e90ef1dc63b747508edb0d4642e483950efa17a000c02f83d3006e00c4836807f09923abc08889d0a17b017c20750b9a04a4aa2836c40f1e9741b47ab842f1e89171e21c842d1e950f4e02f800307a6103c2e382352171171e2e38adaa1733b642648f3ca0c7024c25090b29e874aa433b802d20c5171e02f840f07a6000c7a3908f010e042c7a191f709923d5c7978eaf085e4294352808b1e8a1ca44dc85c712ea073c7ae91930cea41e47af4ad98b462b6285bcfcd03a54296029928ca1271a941144f439e86108c79e508f9dc6108c76e50798f921b0a785cee3085e3b6a4a3cee108723b8a1e9c94709960f4a6bad17d1af5132e32a88010b910f4e4a3805f081e021c085812f15b6000c7b2868b07f60f4c21084c91dc10f4e001817b1dba3cbc75780530512022c26684cb1eb60f4c0a09135034a073c1868d7181de458411243d39d5e3d546ba8d7109063c2c1e98f5f20f21f9439c91a8a0f33c2c198830725763d721e9c02501160a2402987d1221a0c4435788d711b626e491c889721160eb40e983d301620cf4460825984b20b3c448507389124342836c42308323d2a810c6750faa1b2a803c69107f53ff636a87ef0ff61d1433740b3816600627eed00f21a53dae80891a89ed313242638ee49e8f3d1c7aa84231ed93d9e8a182289ecb3d947aa84191e913d9621684211e893d8618681a29ea722a40054f47887210847ab40e781ce21aa79fc14122653cc635790ee82f317fc0bc465b80b6196a78dc05922e926e60299162935b1a948b249a7809a455a4d2c42b22e1268e01c916693371a9495949998d4a43e24c6c6a52571262e02d9252930f018c83c497380c6424a469c06311a525c6213929692df01249464967809a47624b2c057246d256e02d92348ab7016c2ad4957901a42da4a9c62b2171) (q (ReplayFast.packedGroup 6 0x22ac2118fb5026a3d76328850a9157061c2938f9923023f0433a845d1efe016c35286c712ea1ca47b88f5c8a4f3dfc02d86a5030e166c72b8e5b0cee10748a288ab061e3cb4293805f135605047894f51824604c47a85157857e0f1419450fd856243f436550b98bb2164a478c39b2005061e4788f75030e3eec1198fbd217210e410350b9830e23c47ba82331f7a3eec1178f890fb23dfc36589750e523dc68528f469ea3425c7834f4782523c1a478c187025e23c279dc4c91e9d23c647882031f763b2c11682631e7602140c34f3b9f6a3d4453f48f1826a061a38ec02f0d0a460c16a827f923e21dc1054207826a3ed20c3cfbb0e3a3e9c8ba8f75030e006c01b803300623e647898ecb083614bc131908e830f061c02f8f471f76061c38e8fa722ea081c7de8f7500be23c4342827e91e3081c7de8f751e7623c485c8f99028200bc7899183123e21dc10582d51ee13cee1038fbd1eea0b3479d50bd80b61ac48cd4f3b80be021c232845f1efe3ed47cc805b0d6213240178f0704163cec46450b980be42e446b89231efe016c35891fca173017c81c90b904ff09fc7cc50b9805e0f9c292852f02ea3c4a478c05f04ff117c04342079eea017c35184270cf223c413f8f890fb21b1c4bb903920ee43247898141010e14cc7cc845900323ed410382cd05ae05d42a78fc0840f081c1318ecb012242f2478c01b006e00cc0188f991e263b2c297826322a109fe33c84270d46017c0438f7f00b623c43e98fc104fe3e6422c8fb5099242e4362427fa2ae1494297827f1e25455e017867907ce3dce81c8f7291e3016c21386a300be455c4d58f99028223c28bac71d1f4e061c7dd82331f7a45d41178f88a2eb3dfc01a87d9084e017c02d91751e26050404389ab22ae19dc7cc5175806a1a8c3ec842700be24747cc808722af016c351805f08b23ed426486cb21733c1c4ba8f3ba1ba4ad479d471d830e017c7dd871d003600dc01a803300623e647ba8f131d9614bc13190b904c645448378fbca2a310cc84750b9882e423a38ec1871f761c74783805f1efe436420b844708a611347cc8fbd1f6a19dc35286c50a8625dc7659039012224e47ea8f128e3b061c06f90d908a63ef438e8f7e8b4b014c14486a52471061e2d28ecb006242e47d38061030e3ef42298086830f42e47d38061030e169476580311efe021c38ec4170e3944fe2548fb4a1733cb40c38f070b4a3b2c7dd90b91efe158c028803105121ac489f8fbd22a224ac8a191d8a2a3158c2028f4b0836452e7da8f990d16235289fc6b1084e473420250b99e5a158c7838051082e42e47de86a3080a24ac8a19113a3b23dfa85ec4c91e0d42e67838465212f13247da41878b4a3b2c7968fbb212e3dfc20b81871eea42e47d3844708a63e647de86a51e8942e602b809100ba158c35884051256450c91350978b4a3b2c02e8f698062021a7a5c563084210120c3c09100ba08bc1198f891efe3ef402b86a5254e0c3c3ec88db0e52452c4ba90c51f32422409c920f030d16967968fbb0b4a3c1c7b48f4aa12300d40434f4b80ba3d2c8f08f989e97017404d8f4b212e098c7ba822f046642447c45097810e29fc01a822ca1233dfc7a08fbca11f1a14104902b07cd3d2e216843308363ed47a58fbc9ed3105c7968fbb1ed204747da844d08ca11647d38fbd1f3201642b186a30cee48927b4c4171e5a3dfc7b48f89045e08d47ba8fbd004e098c33c86a520e7429c81dd0771ee725dc3624f6986620c3c19589cc8b4b16940878f2d1f763da47d3859513313da604d8447089a3e647da84bb0912274a2d2c10f01363eec7b485a50b2a018404380351eea08b413189c68b4b3cb44e889d721aa16944ee834d06553da67dd8f691e5a43c44cc8fa69ee308d47c44f699f76165431c80610b26021c28b803700663e64789852f13a93d7e1b6827a8e3b111c38e4f5da3c24a9c02f8f2c9eaf44a47df4f51887210847de8f4f9f4e01848374f4da3123e627a5d0711f4d233e02e8086915322a44674f499f8215240ba4f4180ae0c3c7a04f47882e021a7a2c02f0cf21b144bb903920ee0f94104848304aa45a2478c91d1e251c767cc831f1e0d14ce01783e70416149438e431f8d4a14ca169c887110a41dc394820b041208a4115838905a609141d8889111e20c7a260c04d252912ee25d85dd09813cf641c8f6a9e771ca47998d7b002e474279bc6b100b61ca486e8f331af61014044818110c9210601688409e671ac402d8f2f8e52489a2a1d0b91e3114ee2a1853a9e2f149478ac2cd02e53ba602c92929dcf25743224ee5849e0062771c64511d6257a76ec2c7133d3b6e128866e9db340943654ed78a9e0ffa768cb011d9b168c57b4ce38cfa022c0148267016240ec1f24cdf8c7a07f246fc55102e9219e24390d0908314bc1f1483f8fea3c323ebc3c906fd196e31e81fa8b8f017c89a44c380ae4a9a196c32d09861b642338453046a2c0400185c71db23b8476e87d70fa23b9c66f8ee88b8f000c2e384c91ea9171e00184c91e7a1f5c3e88f5d1082219a261c32d00fa000c2618ee309923d1c7ab44c384720cb420b80030986196c41f8ed700ae1a9446f8edd12b63ba46718ee108ba3b6c33b92a9133625d477287290b8e454a671cedd00061f4c7738cdf9ea63da246fc41708a2111c7708edb0f9a) (ReplayFast.packedGroup 6 0x3c1c0938fb4830f00ac74f804f1f7e46a47de869f030e006c01e8f990cee3d8a8a5d0931efd061e7df914b030d487e33b920ea433153c7dd89711f81452e048802b1d3e3efc8a58023003e3e647899243095248628a5c09100563a7c0278fbf23523ef434f921f1f3248947da84a92442490c7dd8f13252a22148a58f7ea44b131c7df522188aa194c2548504a43f00ac74f804f245e46a47de867700563a7c027809b1f7e1a7c72b8e5b00e6221486e8405099e1354263920ea3cf018c90151e18d0a460a8d4c02b1d3e479c08f8fb502323b2c8f58f99004646a479b8fa7040e013c039802b1d3e479c08f8fb523523cdc7d3804f23c23efa8f5c68b08ae48528f3cfbf00563a7c8f58fa7009e479c10391e1243b00ac74f8ecb003a01b28f3cfbf23d63e9c354802b1d3e013c8f38f990d163dfc14584c704523ed446e845722d64854038801d1d9548662638fb4a42f010487c5215807a23528f3cfbf23d63e9c0158e9f009e008c8f3520f87ce0f943008511092a24bc2eb5203825a48ea8f5c02b1d3e47ac8fec04d1efd47ae7df802b1d3e47ac789801f23c201b28f5d1a91e6e3ed4032802b1d3e3d348f5802323df42147cc4f4d80563a7c21d84311e9a3eea8f5cfbf00563a7c8f3c07123c32214394919b1efd47463458234a3371aac8cd51cb838e472a8e6c32f06ad472e092913aa35346a478351c7910a01b28e0d1b10d16010411883fb1eea120c13180b0a36300ac74f802104623dd28d4c02b1d3e044c7df91b11d9646a400d80210046007c7ba8f991e261a348c48fbb2382221403b8417087623547da51c180563a7c3948f7f23231aac4b342d785ae46428dbc6890fea1b6a8d8c02b1d3e00748d451af805601b474f51a980563a7c08980491f7e01b47bf88850d56469e3948966a33f45ac036519d80ce41ba8ccc48323271a141f24f378d6e3cda7a3c6ab003a04347a351918d06082a8bec6851ae145563fe8fc0a2971ca486e82291dd20a0483a8f2c9ee711ec3754f71857e0ca2454c8a902b9081e0158e9f040e107c01e8f989ea301948374f47852a3cee038910304513cde22591489d6341c48378fb5089e12244208fba8a4f41c47da4235888a0fea103c02b1d3e105c212841f2295061e26c8f068057061c293802b1f4e018422891f68057081c7c4802b0d4608d2015c2071f1200ac11ac2351f7900ae2938031030e081c7c48f711d62004c02e8f7f1e0e429446b872920ee25d44ce8fb508c604c41178f751e6e10747cc84a907f2035c2a382551e2600ac8534f37830e3dc47588f7f00ba3c1c852872912ea26747da846311ba24a402384050d8e15743e38f729d63149c0188eb11ea2021a758cf710a4e061c2318fb5133a25d47bf872900b613241148f070502048c9104527840e3e240c38ecb0a4e3cb411782351eea3ef47bf8263004e1a9402b90a711921ca48ec8f0700ba3ac420b8451010a3cdc7d34eb1840e3e247bf85271e5a015c11a8fbd0d4a08bc7ba8ecb004e098c85388c90e524764783805d04520a2c7df828120ee25dc7b891291f4e26747da812b134746ac043499d88461b12293cecb040e3e240c3822f046a3dd47de8f7f0cf2098c3528f571192233483b872911ce25dc8528f070a4e3ed408e86c50562105c211828b1f4e3efc2be8eb08a4f061c231812b133a26047d34207830e081c23385271f6a3cec4d18ecb023a08cc7a38f75045a3cb4131915d21b2281c7d3803708323e627a3c17b0a4e3ed44d18ecb023a3cec103833104663dd41168f7f0656098c1878a0493473cec0c3820708ce0cc40188f7f04664364796832b061e268c7cc918123123f0478983071e5f0b6455149a3840e08cc7ba802f0d0a3cec7bf8f2f1156235c83b82092316082c12a8f13059a268a79dcf470a4e3ed40c3820708ce3cea293c5271f7e45540c3820708ce142c09580791e0e41c426c8fa68a4f45547bf8187040e119c79785270f8e1acc28586db046604c409586711eea3b2c7838f5700a61cac8ec51558ca6061a7b9c6530b913d667b983e4840f3ef48aa8f59040d45567de81871eb23ed432884630a153d660c385270faa3f048c08f991e5e10bc954854312ea3b2c7ac84511f4e3dfc18f8f07218f017409180911e653d667bf81870a4e1f547e091811f323cbc21785431d9600c418f8f071e9f01747a4c123010d3cbe0c38f2f1f7a1a7c3518fbf22aa3e9a797cf7f030e119c7a44527830e3dfc2938fbd08ce3cbc7a4c6b11e9d3cbe7a48f2e9eaf009c13182089e93061c7a48f750d061a147ab4f498a4e08cc7de4f2f8a4e3ef47bf8f2f1e5a22ac46b90771e9208cc7ba4f498a4e3ef40c38f491f3246048c48fc11e260b648634f49830e00bc8c5820b04123c4c16682d704c63f0476585491eb13cbe2938fbd1efe061c8ae8fa700b63cbc78391d911ae41dc8be8f9904663dd48c5802f1e26082c0198141059a0b5c7a4518b805a0b54105517d8a4e3ef40c3918123123f04789823305b2431c7ba4f2f8a4e3ef40c3915d1f4e119c7bf8129133b016c02f8087001e006c01a80311eea3b2c13182091e5e2322455c0571339149e7bf81870d4a149c7d3806108a23dc436189750e5222ac02b8f2d22eb15f48784f71830e19dc33a8f579f3246047e048ab8d4a08a41458f568a4f061c2938f9908ba))) (q (q (ReplayFast.packedGroup 6 0x10478381870d661a2c8f58fb51e9a13247d3844507fa1494206855d0b5e1f1c869413f868201047bf8f0700563a7c09f8fbd0d4a153487c8fc10cea0fe47dd843f0fa648ec452cfe90d8d0fe609f8fbd068201042a690f91f8219d47bf86a500563a7c783810d0116151c1fe83f90d32120c7ba88a511ae259a452c02b1d3e007444b9077015e082c0dc8f148a9b105c2a645ad8cd647c22a6cf7f00563a7c783813f1f7a1a9429fd23b234e221209fcf07253e0d048c48fbb00563a7c29f8fa708523dfc358868b1e0e0434045801d008205340248e571cb60fec241923b110e221444b886b0e52437405880af045235ec7748405071e0a3c14982bb0abe04fc452453f8d160d048c481870d66010422283fd0a7e15342f2906f081a019c2c9454d86821a2c020844507fa153411a81870d663c1c0158e9f021a022c00e809b0092397472c84bd227a103431b8107050201b44438885112e1ca48e092ab1f110d067bf802b1d3e3c1c0248f13003e16b47c48341021601b444380e720723cb450f86590d621a947d38fbd00ce45747dd91ef2193007c21a9182943f3c1c0158e9f00923dfc789801f24c50d06789802b1d3e3dfc00f8f0700924a8c7da811500da221439491d91e0e00ac74f80491efe3c4c00f85ad1f124a8c7da811500da039c79688872072196435886a51f4e3ef48ae8fbb08760d0495040e7910a12cc3948887061e04ec11280e7237d0d061a08fbd00563a7c78392a31f6a04542648fa7088a27421a0c02b1d3e3c4c00f85ad1f123c1c02492a31f6a0454036888b2116221c83b92af143e0f4486484c91eea3e9c34c804322820b341a087d50fb23f047dd854508860ff2957d2af04aa287c1e88f1300563a7c7bf801f1e0e012408a806d1112239c14482ac943f3c4c0158e9f1efe007c7838049143e1964931d2a31f6a0454931806ca5670b541024a1f943e4abe9518fb4a5573dfc0158e9f1e0e01249558228a5473c4c0158e9f0b5a3e247bf801f1e0e01240898289254601b47de88850e524764955c2250d620c3c7d38f2d0896467250fc02b1d3e3c4c00f8f7f0b5a3e247838049022a01b44428729110e40e49558fbd0512476411286b1061e3e9c796915d1f7610ec8c18f99088a28a411b83331ffe083450f52aba5463c4a2d6cf130b5a4a8c7de516f8d3245ba951cf7f00563a7c00f8f070092044c2c390a48b5b00ac74f801f1e0e012493e8f7f00563a7c1188f75030e1acc00f8f070092221c44290390e52044c8ec92970cb21ac47e08fa70d121ff49558fbb0b5a4a8a955c1870d66113c36d52a787a20d5a951c02b1d3e007c0c391831f32111486952a1a3063e6294bc68305b64a5a299cf990d0a14ca94fc44508ae425e84b8fa6a53b0dfc94dc73d05954a5e105919fa33e2342949c4eb15fd3c2e2218f0aa5231f1c32885c4a51b00ac03b8e9ea4f719e47ab52718d32010c1ff50b3812642ca937d16b24bf25f436552578d4610ac01086790a8148de3748252905315243fb8711105217d491b90cb028a148a929c5490b761e02921c66d0cca1e0291fc6790d3e40ec7ab523b803a01249504fbf82820bd40ba4187830e22143948fbf00563a7c7bf8295809a466a0c3c295030e3b2c0158e9f2353046403b516f80860ff2327c04b003a45ba2a0ce7d00e10a568d48fbd24763cb414a8f750cf2150214ac02b1d3e48ec796804b030e3b2c20b91a91f7a10f47da842b1f4e10fc7dd84371f32193c00e8e5d1cb241fc24c84a5246e01b420788850e520a5291dd1a91f7a00ac74f843d1f6a10ac7d3843f13023eea2a0c1871d96105c8d48fbd00563a7c21e8fb508563e9c21f8fbb086e3e64327801d009601b40158e9f23523ef421b8f99087e3eec2158fa7087a3ed420b81871d96007472e8e59110e221483b872904160a5491d8541246e126420886630cd20fec00784808a8312942a083f7216a1a5478982db1f810a568d48fbd1f7e019414a523b80563a7c8d48fbd08563e9c20b840e852b3dfc14a8f06a46f15d42b885f48c9f00ac74f8e5d1cb2042c0868f0700ca194c207864f0a0a15d42b89231893217d20c3d1a91f7a00ac74f8187082e10f4215843f086e3ed47d38fbb1f3200f4254922720fe0fe433886630d2a3dd4292854712b23f040108f131e5a0b6c09d88a99152082a917c48307c91b26092923084ff00e40e391c50efe1494166827f07cd061e364802b1d3e48bc783804900e648bc78381871f4e3efc8d48fbd0d3e45ac4be92a90d8a3e643389227099a3ed2917c6c9030e3e9c8d48fbd00563a7c0488125246a01cc4428729245d48d601591fd1d3d48be03281030502452a256c03b00ca024400c81451cba39640858f631f6a4444048924303be12b47f94295852a424a7b1c02b023e3a7a364c1871f4e00ac74f80231f3200847ba8699244e3ed4364811f245d1b260158e9f003e3c4c0118f9900423dd40c38fa70d32489c7da8fbf099a3c1c04880652112050c7b1810322220f2c8d48fbd00361a7c72e8e590d8a1b2433a87c71f82153c17f871104420e8c135837ea45f00ac9128e9ea44f110490a4f63a3523ef400d802b1d3e00847ba80231f32007c7898f631f8219d40858fbf0d3e1b14912c97d22d601da910c2f502dd3d8e34c854f05fe0ffc0648220830f3efc0c384d9098e) (ReplayFast.packedGroup 6 0x8a411584051e5a12ce14084ad861a0fe62ae92a2876300ac74f802307b2105c91a81870d6604fc032844f08960ec420a8fbb1f6a221c442855d207241dc39484b3232a3f041fc8f75095a3cb42a68ecb09123ac41f18f130a4a419a2a6cf7f00563a7c0119235027e00ec04880190282064c789810923060a0432c8228895b0f641188f891efe00ac74f8023246a04fc4b2830f0e2e0f940c58f13091204e401f91231d950fe60158e9f00463eec20b91951f820f6436c86d7027e061c342917d0416460c1f38ecb059a3c4c29280910f0200e439d9011003218dc0a0859287b300ac74f91fd07f23e9c7de83d91e2615347da81870d7604fc032921100563a7c00f929f110e40e420a91d5095a110c2db8f990cee4a4c1f244ad9f7a0fe47d383d91e2615347da8f63095a1f1c9318f75030e1aec09f8065242200ac74f801f253e222c830888911ce221439484150aba47547dd8473234e1f640218fc11f120bdc7bf91410d4a08ac12a830d254e0ad22a6c1870d7604fc032921123aa00ac74f844108924a82256c3f91f4e3ef40c386bb027e0194908802b1d3e0f64789801f24de4a7a1ecc3f91f4e061c35d813f00ca48440158e9f07b212b4765801d22da3ef41fc8fa707b2061c35d813f00ca484492f44ada4c63dd47de81870d7604fc032921100563a7c25692250d950f669318f75007e04fc1fc8fa700ca061c35d841523aa3ef472e8e590f8e0f647c487d90faa3eec7e08443089215d42d9869705fe3f649298829002e19b4240854d09750f669318f751f7a0fe47d382f51efe1a9437489750e520f621d8c02b07623a7a374cfbd1efe1a941fc8fa70dd245ac78a43b180e248b41d84f159f7a061c35d813f00ca48448ea802b1d3e4aa47cc84411f6a20f67b180768dd33ef49318f751efe1a9417a83f91f4e23741ecd09304560a041868357030e1aec72e8e59020e1c9c41e866d0dd20f641bf8a1f82860b2a1fcc02b1d3e3f5c00d8023003e00747cc8f131d96287c7de86a300563a7c2158fd7003a3b2c8898281027e02449318f7512fa45ac03b810b1ec6040c7da806307f23cb250fd2631eea1a640158e9f1f7a10ac3518f1505ea287c2a392189e2b498c7ba86991f7a3e2478f8f14a22700ac74f8fbd08561a8c88984051256450c8a55113827e00ac74f8fd7003a3b2c04892631eea008c7cc8699003e3c4c00d8fbd08561a8c889801902823cb42b18fbb0a8e0ff493884551f6a047c2a682f505fe4a347c48fc122d625f478f454d8a9a0882889c02b1d3e3f5c00f8f1300463e6400d8fbd08561a8c9318f75027e00540318f7f1e5a424c2b187291f7625d42a38fd902ea3f0417a8f1f1f113f5e0158e9f1f7a10ac94f88850e52452c9318f7500563a7c7de842b253e221486e86a325561ca4202916b12fa04fc14092af061a06047bf855b10ca3e240448fd7020a04b47da9113256a1b2a7ebd2631eea061c09f82811f7a397472c81dd1fae4ad410682e705e248dc1bf4fd780563a7c2158fd6a56b1f1c1ed8356a55f00ac74f8fbd08564a7c44287291af63dfa955cfbd0d4600ac74f842b253e221486e84050aba1ca409f8f2d1efe35ec849830d05024a8e0eb918ca5433e648df8fbaa31b018c8c681a8a53f00ac0398e9ea4cb05140b7523d80420464880927aa45b04fc032802b1d3e48b479691fd027e00ac74f923d00e148b6015922d1d3d498e01591f1840608ea8f7c6a50a5719e436243b182323b2a122c6b1004201340388887110a40e483b872921ba0f941f38209041635ec114840508ee1444295838905720ec41228629115d47560329128a37f007c94a90ff10d1469e3e991d4a22700ac74f842b0d62013417a82f71e263f0400f867500e63c1e8b5897d1339175e81c804d004619dc43583e707ca11e430084e110fa175a1fcc02b1d3e45ac49480731dd2008c00e8fbb1f323b2c1a0c69908aa485209fc3f900563a7c7838049027e3e6401191a700e222143948f7f06824762293c2cd04150d0629383f900563a7c7838049027e3e6401191a700e2221c83b903906823dfc32c86a507ce3ef429282311eea082c16681731eae071c765452787f200ac74f8f07009204fc7cc8023234e01c4443903906823dfc8df91130cb21ac435283e707ca3e9c7de852500ce471476584890a4d444e1fc802b1d3e3c1c024813f1f32008c8d38071110a1ca488951c18d4a1f6486251bf9f120fe40158e9f1e0e01247bf92651e593c5e1f38f170415469e8d38f0687f304fc7cc802b1d3e105c21884351f6a3eec1fc91af82163d721fcc3f9110a226c394888700563a7c09f8f99086e3ef421a8fbb083e3e9c8ae8f2d08623ed420b80231efe3c1c02486530a1604cc7658289227f022c11290b581de3d360be886a87f304fc7cc802b1d3e008c7838049235d04fe1a08f7f00563a7c7838049027e3b2c1fc8fbb2312151c7de8f4d1eea008487c91a700e2105c21e913f2169469e01581131d3d43e644290978e5225ba7a6c34100820fe47dd8547027e3b2c783869924e23c2c254909687f304fc76583411e0e00ac74f90f91f7a47ac7da81151e9a0fe287cc02b1d3e3c1c21f811307f30fe49464f159f820bfc2a78a1f84420ffc2a6c0d102e50fe67bf802b1d3e3c1c442872907f225bc7de43f99116418409f8ecb0682)) (q (ReplayFast.packedGroup 6 0x17842f781b70366061c971c10921054b8666785f30bc212fc6f892d9891a2a024c2c36706f209ec2f981b50bc206dc84484bf130a37c49268cce930b17842f981b7036a422425f92bf06ce0de413d803f006a06dc0da90890036084c96c8267130a31f408c8d9725bf0a2c355804d21eb0ac487a8228a5bb3fa48d4498584ce06c4246867d0c9a2e3458a8b93130a0a2c83e83e925b7055c68c52d9806a006c6328cb1036e06cc14586ab009a08a446e916b0212061c65252bba5b24aec66552d984c6099c6c252d7a5ae0a341448db0a5af17cc2f485e10bde339c96ac28b21054b4e0db81b302114b466cb828919dd435e1bc836f21ad4b3e0db81b30212408c140810b1e754b368818070a5970eb41ea52c9a592122c2438cb6a59332fc2468de0a58f04ac81152c5825a408a961c22923a6340a960c12b01fd4afe0da81b700314aee1328caca57300d400c52b78216408a95ac97d22d64abe0db81b300ee061c085810119494aae05581c28e6f13ac2fd80ab03861cdc24a52a78d221a3c2a8490d8c721eac0cd859291e723cc48652a390361b9c2fa52a18326066400c48eb8c4a203c0d685ff11d54a7e2ca85990a2e172a946c5170b66154a93ec24f053d12562fd8494a4c71d8c3ba866ea4c3189424990af0c89497e33586630f01494e2ff8f9c89270ed424952358bfe3e74916d0370c8948762788623243317fc7ce9211a06e191a451c8a312d147f606681cca36317ac2f28592a35f07548d3d0490c893e761c780a503853e4e28584ba9d2f3e4c74b841f1f393dfe85985f485430d941b08f7e853b0a841b6829ca317063414d50538f16414a618c7510ea630c28b6c5fd1275455628f814a9e270eec3198834904b053478941c5871e07143ab88bd136a20928a5c2f90ef9448e3a08a1ea0af037c82b511386ca0d841b1829b21df20e419350638d2e1a4c41644938c4a124a412c6f50c0e20924abc60712ad125623b8494a0a714442cf856ea00f0ebc7bac62b1ee940161d788329faf0e343ab88209fab08341608300816b030405a4fc1841a0c0205ac0b500313ef610682369f770afc1824fb58bca12f27d3c69107f93e66319886c891f11dc24749af871a26bc4104f89936e20d27bfc0f70531250e45e89429eeb1e2c4194f638726182c37688229e5b209c13b4f23841a0c0a78ac5170b213c4e3a383049d9711dc2704eb19366241c3204e9f819209ea73fd05309c139e62d185cc9cef0eec4198fcb03a9397635c87ba9cb71c6c41a49af935e0b8272bc9bb13633f4449d49a7906a24d4270496586e609da497c6030e9e2082462c74f129922e6802882087bf02ac1ef4893877e0a7a445c795106521b61da84938f1a20ca1efc3df038a1cdc24941c5871218040558157038920a607c829e8e6f24bc45c47178d7a49b22bac4810be914ce4d8892f092912b613a824d0e0d11e6020900687b305ec3c383288763019c20743199142231218ac3150632016c02c8e7686330c5473f80571cf10c56025804d009e3c8a130c04d08521ac493042078d0a3d5a0f0c9c901da27120e5c45321dd061e024927c827f462c4658076811f00e40bb81b1039617d2015c187027e023c8ea8fa700561ac47bf402b92ca081c4148737030e04fc04791d51f4e48d406f802b1d3e395c72d81e11e5a1ba47bf8073110e221483b872921ba08246bd840504c2095c18c83150302224c435847910d907860c3813f011e47547d38717110a1ca42ba888720ee40e42568f130282018c4b2820710521cdc91a83d900563a7c72e8e590dd23b2c04880390212078429980390d16418c1d84717840e1cdc38b44ad90521cdc0c3813f011e47547d3923500563a7c72b8e5b040e12b47bf86b111162594169807292cb12b47c48829011e061c1ec86b30ce21a0c8aa86da9117061c09f808f23aa3e9c1ec84ad1f123dfc35882070e6e48d4359802b1d3e01cc442872921ba15d477487271f76199440386da895b12b4103c8290e6e061c09f808f23aa3e9c91a83d90d6600ac74f8207083e10a42128f991f763ed43c288070ff63e247e082d711a245ac8d7921c9053061c09f808f23aa3e9c1ec86b300563a7c414841f085210947cc8fbb1f6a20f6400878490530f647ba82311f1212b60158e9f030e04fc04791d51f4e3dfc3588737246a4a7c4d3888505021ca486e84ac8e6f061c09f808f23aa3e9c1ec802b1d3e006c011801f003a46c47cc8f131d963e248c48091040e3dfc7dd898b1e5a1b760318fd4876344f41fe408f87620f6404784571f6a105c015883d1d3d0ec61ec808f088a3e9c44287290aea437422b8fb508b63eec20b9235027e3dfc3588d7b1e960ec22bad23505023dfc2a6c6b1045112b62ad8d7b076310142568f2c811f00ac74f8f9900460f6420b9235030e1acc09f80df1cae396c1d88fa70a9a018c7bf8f2d0d6220a44438885207241dc39490dd0ab635ec11484051dd23e240c0831505020a0c2b38fbb046221ac39384611eea11e436e8fb50d0a25b48be83e704161d3439b808e8a9b3e641d88fa700563a7c0118417246a04fc2a68f750d0a1ba47658091105222140928575027d20a620b8717a46a4a7a374cf57023244022bacf331efd15367cc83b11f4e00ac74f802307b2105c91a813f04624a7c7bf8f89110a1ac439490dd1156) (ReplayFast.packedGroup 6 0x246695f8295000e0d9c1bc827b24960ad244ac26706ce0de413d85138be6178428940ad86ce0de413d92bf052a001c15a82670be6178473e80ad0a2712f49738c84815b001c1b3837904f64afc14a8e7d18b6166c15a8267003617cc0d581b10bc206cc27380ad07ba19f424684bf162a2d4432992c5175631a431385ff0c86022c0878ce312ba02c420b8895113244a448c8c8107d2467c432851309a223fa056c36706f209ec95f8295000e39f415a826700360abc63e8203008209a422a91291902467c9628c690116043c056519f836e015402c8c69240631c2056cc6d06ce0dd446488cd10ca22640568151029e2a0c53c8545061139f615a85f30bc200dc25f8e7d130b06c40d989849cfb00dc1338c3e930b04d4434c65303f50ad600d85f30bc2319401b8035006612fc65b92bb195a329c15a8cc710d2261461fd2c9150126163598465236d21a66538cad196e0d9c2f083750bde334c184855913091fee34487fb0db50ad633e90a711a241dc83e897710ce21a465f8cc308c644a465d841d0d461b12003c295257e006c003919f19761aec15a8cc70ce630fc73e88d1082245ac20b92ae987f006c0da81b7211200fc65b8ca725b232fc08f8c3ea5b310dc35d84110892330c434891f111e4aba61fccb7086e32fc433891f111e01da15ac295000e467c65d86bb257e17cc0da85e1036e41c425e82b5211200fc65b92c9194e104420a844f251a330c2978c3e856b001c65f811f00d64afc00d81b103664aec656867f1cfa233447382b505620f4414092d3026e07e28cfc007052a4afc00d919f194a044c2a08cc70d664b6420f8425085232dc65f883d19854b6600d8113009e01c4442872919621ac48ec519f80364b1465f84251a7139f695d8209195934e60278cb1172b1ac49674007852a4afc00d836706f209ec08c8007172a34e40278e7d0a8233fc96982811b521ac411492cf11ae107c83b8de904d2010c6c04541809e19cc21586a30a8139f60278119003639f496c8de9008636048cf8268a5b3046420f8ce29cfb19cc21586a31cfa48ea69cc01b1a7204641338e0525b2221c47282b105024b4c0c38cf2a5b319cc2f981b50bd217842f781b7207241dc1348d7721123774246843707c934e62f985e10d76104420b8441097e34e4962826725b233ba69cc1190092338c6f48d970512424c881923a972b001c08c8267257e006c5ca848b25923874021800324f6233446888e722d60ac414092d3030e33da5cac5f30bc212f41b3837904f6492a5c9c04d0d4a4b3a298c417087a4754702400782320a5495f801b172619fc7ab88d122d614c45ca867f1eae23448b588cd11320464133801b25da105c0368007009202c42458d38a5db19fc7ab88d122d6233444c811904ce1ba491d80070162122c9648cf71bfa11148ea4531972619fc14a92bf003641c429886e9175f013c5cbc04d1b3514c65cb867f1eae23448b586b30232006c2988b95809e01b2298c5e106ce20b433f8f5711a241f4133801b06f209ec7088531100217cc2f081db097e377424683e9175e1d3c5d845319c22080c1b385e106ea17bc70084351bba01041848d230aaa0b6c2988b94972f19fc7ab88d122d6233444c811904ce006c5cb92eb8162001c03652dfa5be37f421d8e00a5bf10942148e18972f19fc00d848b172e2ea420b8457088a1ba40278dfc9a7333dc8ea8dfc97531acc8db4b97891a19fc35992c9236e105c22586e9009e37725c9c2950d66046413392bf00360d9c1bc827b0be606d42f085ef036e4b7c844803f0d1a084c11884bf17262a0424692c91b7a365c026806d110a1ca48868df90e721f943c086db08c2154a5c9c5e10be612fc1b381b10bde20b42ac8b9717262c545d88ba90eae055c69c4b97891a36f46fa8d1f05b22e5a96fc26700d6006c1b3837904f617842f78d69046e0134975882d1b1a4bb4241848d25be35b436c88070082155485552ed8d6601ac2f985e125da4bbc25f88030f094bbe5d88803175e1e143a8874f008a2e4c0b68ba8a5db17cc2f092eca5d70464133836706f209ec2f985e10d121ff496f92eb25db12f45d652eb8d661e1436d8d6d082e19f41f292e1a1fe01c296fc6b3091a122c6b687850005140e32b850299c712346714b8d898e32124c2c53505b62e52157c2af008600dc63a42af98fa00d46b6429586f20dbc14d92bf06ce0de413d898525764b841578295171a31d408c92df1ad14ba631391aea5cf122c54052c19fd201c25c6c67f052a0abc1b3837904f64afc4c292e10dbe4aec0db81b304d223344c188e70dee4b942458b8d190a19346344b8d852a0d9c1bc827b257e261497086df257619fc13488cd13061bdc24588e725ca0464158828b036e06cc6738d9f0c9b04b407f4295855e0d9c1bc827b257e261497092bb003632b4632867f04122324394829519610abe1b3837904f64afc4c292e125761934656867f006e1b7c00d81b103660824466898311ce1bdc9648b8d194a0a3415882af0216482a5c6c1b703664b02326c5e10be64afc01b84bf06ce0de413d898525c21b7c95d81b703662e3433f8269119a260c473864d0dee4b2497292c119dd4b96146810f05612e3601b81b7036635b42468b8d051a01fc07f8ce0a5c34aec6c48ccf003609a4468916b25c200dc64c85f30bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x4646524923a58e248c64c869f247e31f44898c8b18ca4b242a18c84a59311249628c9906f20dbc634829f051a2f8a963c9231932244c6458c8109b231a45c692c3836206cc95ac12d10d12e366408b8d193149360968c84a263016c4cd4923800e48fc63e8913191631944918c85249a150a491c6e10a963204351926f1942248c898805b18ed44c60da81b322e61014638855d0341248e0148677124624a481c907712fa0f9493d9283090631d464e8693226149be35c9280a49b1a7435086a3194249ac640523f98ca001c1bc81b506ce06dc844827518ea098c91f8c990dc21a440da81b70e162e948fac3ed0031244e0038379036a0d9c0db91f51226319463e8691211209d463a927b247e41dc64c89770dc21b2c3e992051939244e489926f249a32da5d5c0070d261b840da85e106ea17bc0db846f00321aec01f866f2502154c3a287f9175549be0da81b7211249346568021256a1b2a926d26f2351452e25388fa9227166c0038379036a0d9c0db87c70fb21f4c3e6914b211209d47f6891319a6363491e804d1b693fb666b8d91247a01346dc49139226209c7f652458642067a901c0772352047c65f4fed836a06dc7f6870ca29717842f78dbd1bea452c6fc51f58b36001c1ee92030f8e1f643e987cd23ea17842f78c7b193a32848a5c68f12261ce4413914b0aa547d600392030fb247d4922903912ee493495452b39b621ae46dc524d800e480c3ec91f5248a40e44bb92870f9a1a74352924d000d47d601187cd0fa619dc443916b207225f41f392870b3e4acc34e91f4a56745ac4be9287004619dc443903907ce1494961888521ba4abc959919ea587398c4898e5ea5671aec8b5897d250e221c81c91f58cee47d2957c04f080949366dc928124994916011867712720f9c8ca8525248a46a465a5245a35206c4653924519a5492e0da81b1007e05c2901c677036a06c490186c7123a25dc4be903920ee45ac9578c6518da00a410383e7232a31d42928c9d007e05de17f8176a4071a7434f86a12496221c95992af2405492e81c924aa55f008c8d492aea5673264926d1a9199d492e350869f0d3a19dc8fa8c9924074a0465051f5804647cc1f283e7090614948fa8e5f2502399a8fac68f122647d4731519f9c2a244c7085151826a40ee32b81fa9cfb04d40434ce38d222d4262dc6a10f9a1b1a61fc1b5036615f40d04bab904e0de41b38f0d0e222ea610c827497271a4422a8b51894e0fea598c65507b607f258ac6690e1d2466413870c912b1a1c23086da8ffb200436d42958dc23ff436d40ad8ed21552003d2bf00360d9c1bc827b0be617840038ccb015a12fc6f68295192a00d401992bb1b0a34cc3fe889501022464710846508c638fc718852f22a1246608e84891411225670488951a064b1c710848908322e8244ace09021e225448c841b130a38c248cc135140d225670484c91c411ff6003836706f209ec95f80ad1bda0a5464a8035257617842f984bf19961ff444a8d03021e44a4040844d141212247104895836e06cc8ea808102011ff600392bf052a32540198d33006a361495d836706f209ec0568ded1996006c72782070ffa233447388951c7e10bc71092e5258e340a44ac007257e0a5464a80351b0a0d9c1bc827b015a37b4665801b257600cc69990b10ffb081c84788d10a5e41f4718917d055f26147104295800e0d9c1bc827b257e02b46f68ccb00360a546c2803f055e38fc21b87fd172636b23fec00706ce0de413d92bf015a37b400d8ccb052a361401f82af1c7e10dc681923b110a1ca48528dac8a97112489442af9bda0abc20b841f20de3822157cded052a36141578887110a40e439483ef0a9638246d6867f836e06cc35889672585152e33f854b005608c46d6910d1b9d19fe6998ded036217842f78e310aa6210429784891c42112c5d180ab16610abe08c82af056a01c47188d5b009e457470442958232081c468916b0cfe38fc14a8e09009e107c038467f840e23448b58119086e0fbc0384295840e234483e916b216248ec8be8d031e6e3882056cccb0036010c01b80412576361464a8d33023202b414a806d07df01346d642b5809601b2157d1a9030e10a421d843f1a0638247108f371c7d0a56665888720ee0824102927b25661a0c1668e3f1b9e394c3fe82af1c620a549068e08855f151492f81da852b10a453f40ad806e325408c80431b0a0104699801b07e20fbc0568887110a41dc86e8209040a49ec9598683059a38fc6e78e53088a116c70487fd1c6235e43c087391cb102b620b8076800f4afc1b3837904f617cc2f08295000e0ad413380ad112a00dc25f8919010249341578de50cfe3784964811d141119fe232844d1bd219fc6ee49198bc200dc2f984bf056a00dc1338c3f026a141a33fc67f0d46109c58a4895815a0d9c1bc827b257e0a5400382b5191624648948c81112a12341578c7d0cfe0104134907712ee2d4464886a3084e1b125a8c4830bc217bc8558ba90aa922560038295257e0d9c1bc827b056a02b444a891922523204645826700362d441578269119a226405892c518d102c6045810f01612d462f985e107ba106c25f8ba092334afc14a800706ce0de413d82b5112a17cc2f08b5107ba123425f891896a3105c1578c7d0cfe115c2208c9119021a8c58ad03b04d1) (q (ReplayFast.packedGroup 6 0xd2444a85c920961ad494f41a1800e1a1c0da81b725b2006411b8355202e0682516ca2d25b22a4a516d2bf007e1a1c2f085ef100222542e5866b04264ac42ac4a0b87be06c40d9883d09fe07f248cc007015a17cc30784fd08f120f650c8737945a14061528a0a88f306c40d981fa87bf001c05691a90d0e22941bc81b503620dbc2f085ef036e1c2c3348019107a0f7c40188950db61544118829b008a4b4c91f92d708f20d3c0b94479800e1bb40d88b9117b22c7c5f38a190706140439b8bee87bf001c38685e1107a06dc0da86870e16006400d8669015a46a445284e70dda0de40d8836f0bde246401f82130536156468586db1002214c23c92d717c62e4458f8bbf17ce0f7c5f54d0b882e118422592d3247e01dc44390391a1634ac6f88e5f972e3772685ce111cbe13646854d2ba35a47cc6954919800e17841b3883d036e06d400c80ad03620dd42f78045060649ac2308918a4d70d9c1ba883d0606001c05681b7036a1a1c3858019008a178433481b10bde1b6c40089198aa205ca41ec919000d06862f785e90b1e48fc00d81b5036206cc11892d703fa06841e8831500e2221c444907711ce0ab441e926b198643cc65d526b84c636246708f471ad120f666b8df9040e364223ccf3725b204b41fbcfff184102b634385e10bde129c22b847907ee1c2c3868669107a02b43c251a9914a32641bc836f05364b4c63484d920e2320247dc3470609229600386e12352229434388fb24d61c2296cd2d90852107c6f252d99bba10d470052c780420074656526b8d661c8c93588450db5229600391a92296140c6638c911bd2007408c88a51b021a147bb86e9009a36a27bbc417083e44a470248a599221a4c45292c70d3a1aec7bb8da900e222149679290a58f1b8434988fb1b5249ac026912900e2381444292c50d624a46394896719fd43ce02790f31af149ce3598722a4d70de41b781b7036613f43938101053146a61b3837922ef09d461fc1b7036a416a452c1b7036a422420b9129114a320463e8c9108361acc36d88011915229620b88a5083e10d47028e010ffb1acc3fe48a5882e37746f484290d661b6c4008de48a07001c1bc81b506ce06dc28188a5187e45dc8448275229545de20b91291fda10fc21b842b258d3fb6640841d18f930fe00388a50dc2140c20b8379036a0d9c1ba85ef036e2eac348908904ea30fc6328c75190a098c013927b084610e44668c811916226435d91d512aa31a42bd80b1090619bc1fb870f0ec21d1261fc1b7036a140c5d59089114a105c21e842b197e45dc0018dfd24f647544688cf722d6061a5d5cbab086e10f46f04bab990a10bc63e497f856a353a452c8a524e5248e08c85f30bd217842f78d771c1a098c93d88cd11ce0ac41458d9a914b140c1bc836f114a32644898c69053e0a3454d48a5836e06d48448437196e0064452891386f20dbc0db81b305360422452c03f1a3e046400e8df106f206c41b7829f19de022c024828d163e084c5df814f10d6221c0364503836a06dc48989231fda49cc844926b003a0464281897f114a1a8c0278071110e22148b5903921ba25f49578bab0aba4b1461f8df10cee0f9c3638525252130fe9438b9789b233ba4bfc5031246244c7f6927324d604640db81b5211230fc5d5897f111e4b145cb4c3f86f20dbc0db81b308920a6c08492d717c52eae71a92871bc92e5e00e923b00e233ec0258c3f19b522960db81b5211238346ee92dd250d140e4898fed036e06d493990890a064b1c491926b023200740038693114a152c5cb869d1b360134967807121f233ca5cbc6770dc200749408e150d422e5c443916b207225f41f286c709061f2438388271c212e5e00e8b9700e12296003891312463fb4939926b0a0606dc0da9089258e19dc3608e010d7644a49408bab1c76372435087cf114a46a28e7c483239d4b1e6f2854b1bb9140e00386e11246244c7f6927324d6046400e81b7036a422434986a3009e01c44438885111245ac44b90dd11ce25f4957855d0a06379496386751bea06dc0d986510fee209c384870710c6095424183d101620ab48e98ceea58f1a8c0da81b30d8e1f1c79e8df922e606846a345039246244c7f6927324d6046400e86a3009e01c444290dd255e15748b5897d110e40e420081b7036a4224360867707ce0f94363852509064a442378502a4d7330c93592d8a2971a448a5526b8216408c91f4fed9246244c96492ed19864b1c96c8cad0cf20084973916b12fa1b1434e86a124d63fb2977c28125a54bb697681b7036a00642f985e1211212e40d88ae514ae083c0558a86a5db248c964891325f24bdc97792ed25e54bbe49192f925ee244c6be800325de362434f85431ada110c56d52ef8006244c6be892325924be497b92ef110e40e478c8d6d088628c48ea8136a5f30074351804f247a000c2648ce1259e35a297bc5f30bd217842f78d77172e48f297acddd24ae35b2979d23d009a368a978c09f10c94bbe00e8071009a012c61f8d40a5db098c93d923d119a012402588e705620a0461f92d319b54b9e038804b25cd4b6696381b5036e422400c8cb700364b6415a92e7987e32aa96cd16b12fa4aa43528cb0a58f06d40db8cbb258e1a8c0279089196e008c960d2c125514b2608f8119197d4b1e6568cbb24af013c92b523f8226) (ReplayFast.packedGroup 6 0xd9c1b781b7053233dc1448019006a09d40018263140501be1bc836f036e06cc05681a1040a37f40378e250536042426c8cf680df1ff400386e10a0602b40d0806f0d661c9c1028c851bfa013c472837906de0a645ca8d9e8ffb02b40d08205190a140c0378007082e1f0c96f42058ffa239410281a109d2223444b8489140e32ea44bcddd009e13246778b951b2d223610287fd11ca13a405692c90906140c0d0806f000e17cc1bc81b506ce17a42f085ef036e422413a9255162622346bb8e0d04c6225c474916b240522362f985e90bc217bc0db81b3009e131c2648d892106098c084807105022232589cb13197523960da81b7258e422408047fd840a120c28180ad034201bc0038379036a0d9c0db8c651902122463e908904ea49544724205800e140c05681a100de17cc0da85e1036e08143fe8c75211212e458f8c3f24a91ff610287fc963f239464047fd834232043fe88e5898e32623fec36706f2080c13a80070a0602b40d0806f0d0e06d40db86b324aa436c8fa86db100608da3e1c6870ff908160038503015a068403786870be606d42f485e10bde06dc9648205082e109421892df197637748448d7704c61f0c44b87fd1c19225e0db81b325ca0ac48e98cf28f87007447288e9112e45ac9754205834208143e18cba9627131c66747c3836a06dc3e18cad21120404503c4c91a7232923e1c04f004232c426486b1259e3292102c503015a068403780070be60de41b385e1003a2c7c101884104ea081425c8ddd24aa1ba62638df0840b1f0c58f836706f2080c13a8a81036a06dc00c836706f2080c13a801d015a4b240d081b100820fb41fa8a0716262e8c09b86e91a46055c03b88cb04091ba600e804f0dd201c432c888720ee081496792da963f06842f985e90bc217bc5f78d77003a2c7a5f7c7c3003a02b496480070a06068403785f3036a17840db9089097230046cd804d00e2221c44288970e5202c48cd8bee9803013c2f980ad0bc206dc0da908909721f0c00e92c90a060684037800700e2131c443889701622fbe0da81b717ce416c92a4be78be60de42f4836f0bc217bc0db81b305364b8a58fc04f18011f0e3e188850e52221c131801d015a001c28181a100de2c7c5f38bef180335a426486b1259e33825f7c4c72072095400e85f3036a17a42f085ef036e422425c92551be20f9432c84c921064b3c6d84be784c609542f981b50bc206dc6b9908909724954597ce0d2336366a58fc1a1175d1f0e056920280df17cc0da81b10bc206dc6638c911c3a381400e92c9084a013c58f806f04c6360484484b908da37a4597809f003200fc69787c3171740e4435815107c501be6638c911c3a38149648b1f009e109400e85f3036a06c42f081b71716360484484b908da37a45978ba1003200fc10c8d2f1802055c03790ff07c52e2e58f804f084a007403886e9110e196444b80b119fe4b3c6d44b1f809e109400e81b5036e06cc2448de92112360413180711112239c264922319fd21062188b1e8c9b19346f284311c31193621a843b1bc10f7e13a870c83430f7c85880ad07be17cc0da85e1036e2e2c0d09089097221020d0c00707be2e2c370864d18ca02b4642811d0d0e17cc1bc83670bc209d40d084b90e152e2e3268c77015a31941ef8379036a0d9c1b781b7053632641458bd92112111413a8c7504c62e2a5eccc8518ca17cc2f084b918fa12245f3464d815a4b241ef85f30bc21934658804d17de2f6425c810100e22214394919b1082333a5eccbef0c9a32c402680ad25920f7c0da81b7211211145ec92c7199e32de038910323352fbe3268cb1015a32fc96481b5036e105c2188cb721122f649638587199d19361ef90b10c992f661b38379036e06d4844827507be02b41b791d5241a04dc14c823706aa20f25dfcd9f0862365a2c3c04d0b0e466a48cce25086237c2420c0070d0e0de40da8367036e2462326c0ad25920f7c00386870be60de40da83670bc206dc32684b91082246637089190e15210600e81b5036e229400c803f177e01340388887110a40e4394919b1c4a37c469a8489108247a471a4bbf914a06dc0da8019007e1adc6cf8d971a32122403b8887207221048e48da2914b00744528d9f1b2e35a458fc207205645f2452c01d009a01c4443888520ee1ca48cd8d89040e37c2326d08507bd068622291d5241a04dc11b835503410f7e0568503036a06dc6638c911c3a36a41ef864d1bd10f7e0268119003a12242188071110e221481c872907ca19644b3822925de33fa056c503114a02b46638e4319220f7c6d4804d2336235c83b92bf008200fc6f482071b010f7e05681b5036e0f7c326d08904750f7e28180ad19220f7c4528913198e33fc7218d2f1bd236a40458049003a3d1c8cd843511ae38b443589810276355a1efc503015a22941bc836f1c0a0f7c3264a2d836a06c401f92208c9b140c05688a51c8606dc0d984d90c9a33fa514cdb11b36282e26c8ce69233416c13a40ad86ce0de48bb80ac820300740118cb6815b06dc0d991a9015a042c080923e815b22941bc836f015a0f7e962829e83433ffc51440ad914a001c05691a907be24649698a0b03424b5c509906f1eba4b620d0d2d3114a4b5c00380ad23520f7c452891909fe41c49698a2d034208dc58f8045257d2c7e2f481b3100e))) (q (ReplayFast.packedGroup 6 0x101451685450b8206140c08d331ca620b45398a710ea20572420d177192a36144208e3f087a36b4026923c908336b46c288411bda21948c2d177192a026c8c24865a2ee3254026868b003a046c0888d0309ce17cc2f0809b097a01c4442872921ba463443283faa31b06cc222845b1c1238c43588d7b1e961014114830d1ab61574140918c908345dc64a801d108145de0888d03013645da088c09b022232542648e0900c2001a088c09b0222461627385f30bc212f4212843d0862382471f8ded0d1608d4432c00d000d04460458111009236b44328d5b003a48ec6b8c885051205f2432cdad003a01248ae923b110e221481c84c91c1235c4394822b061a21926b8c6590d4a1abc71f8e59129611146b88deca2bb109421e843b1c1238fc8ae8e3090cb06d40d984c91c12019c0cf417d91361ca411280ef02fa219250ac289142945f631981d4a2ef017400350f580ca4b4a298c4250a6142165d592c11bc140ee712919b1b3d405e7068d5f1b62098471a4fff8c160e4c4114fcf9f9e0f5278eca05099a31962648e0c96a3182c4114a3b899a333a502c5f30bd217842f78cf72106131c67947ef836a06c48dc47858ca607f22a1cdad1ab638246e78e210d6210948ef451380de1e146348c7700c631c42a18a3b046231ec1878c650fde3254133836706f209ec1ba836f064a02b4502812d0a2528ee037878518d20d9c1bc87ef04f6011c64a8c6500ca320463b86b118ea09a446487290a2604b45a8451398ca325413385128fdf150c037878518d201946408c7700c631c463285e906de0dd42f78a3b04c631d41188c7b064a0c3c78e87ef191616442b18c189e3b31dc1bc836f19320a6c695c28b179928ee2a1806f0f0a31a40318c7118ee019464080ad008e17a42f78de519321acc37087ef191616442b18d2b14751fbe2a18295082e11843f74de5851649748cd42958d0e0dd42f786b305291fbe642854300de1e14634806318e231dc0328c8118ca02b42f985e112b6131c6508c990d6a1fbc37081db18fa12e42448a351a5703dc393454380de1e146348065190231dc358806318e231940568047192237941458c991a563214211895b0a86328463e86b91e3a1b848c28c9d0cea26744ba872921ba156c6bd840518f60c342ae84c49e3b01bc3c28c6900ca32046488d2b190a108c63285f306f20d9c0d885e1036609ec64a84bd04ce122c5d0823f166211c2695c06f0f0a31a40568c651bca0a046954de598d231dc648806519021ac403180470452235c46c87292072239c4ba8de5192a08fc78e80f71ffe4934358899d098e3c6433a8c9918fa327437086b923093ffe6388c77190217a41b783750bde328419785990ad63d7618d8bc89e3b31a463b804700ca3204358822911b2239c6f28c9511ae41dc93d8c750d2600340d881b31e3a09548fc82209e3b31a463b804700ca320435890f49a5706cc5ecc12d02092e3e0128f1c8f0b31dc144836f01be0de414c8c6506ce2e3c3c28c811a5631dc144836f01be0de414c8f5d089611145ec4f5d9a561a1c3c28c810d6e01bc03386db0d6e17a42f7840d0fd220042c94d2b80de31dc14480ad008e06c40d98c910d4a34ac91c83d10cae07f27a3c6bb240d379613382b09a7341fc253827a9a5701bc63b8c910d4a0a2406f80ad008e06c40d9813717df482c91c4b8f84f632541338a768f0b1e1464580df06f20dbc14c8b8f026e136464c8107036606c432981fd07b6213411f82370d1a11848694b8f836206cc0fd8653099232123c2cc7701be01bc1b7837905320a24358804723b2237426484d91252321464c87852386480465047858b361004632837906ce17a42f784270836100c6488c7d0d66041c3c2920704f632541338b8f0f46163a056c0ad17de043c0898c6497df02b4085806f001a2fbc6328ca5259201940318cbb196232ac67d8cb510d2330c685c429131521a60d881b310d133ee0d881b3187e09844348cc284c3158c1304c3f836a06c400f92c72442329a5f7c0ad021606c40d9811d023240ec6424b51836608a41408104815b01bc02f806100ba2d445f78985015a30fa656c6b1229d30fe65d810f19e52fbe5f78ca5023a33da5f7c10f022e32fa5a8ccab021e336a056c06f00ba02b402f85e90bde01842c881b1021606cc0fd81f906de0de414c8563109e041c96b8a98815b330c0878cfa80df02b40378b51010a2fba3fec0351cf9081e01786850ffa081a600cfdf14252d46056806f16a201fc5f7c1b1036640ea5d1c59321e12e5632b850c96272e54589841d086638025cacddd1bd2109c6f24b13962638125a8c06f1cfa02b258fc691006e11645a84b13883638b23fed02b07c91ba6211842f1bb9140e3748ddc815b02b481180ad025201ba274c44723a906862f985e90bc217bc65d82631aed02b61bc81a1015a01bc003836f05321ff427492d7112e2394503927b11a241f42818f1925a1281e67f82891b5123966b4828919c1225e37091e4911b35a48528d8089d302b43fe811d06de0de414c84e900dd1ff61b78379053202b40378cb1194a045c14484e9836a06dc00c85f30bc200dc25c807f142a13a40418a128a0706d40db8037003108162648cee834301bc0da81b7257102b6056806f021301fc95f40ad997e408c67b810f1b3e32fc0378379036a) (q (ReplayFast.packedGroup 6 0x1154718841703620b4c729897112ee193c83b8d5b04f2082a169c2af1a6606d40d8854f02e10abe0738e210222116464a84571c7e19e42208e09009e1a8c22a8e31082e317c0d59295134a22143ec87cd21ba3ba41698dac8223039c7108111001a0abc6f684f91082340c032805d00c6382464a8d5b085610a471f8e3123d61a2c8c491bb19960ff46998e5311aa0074292813b1b0a1a0c16d88a8908336b427c82af1bda044400680e71c420de41b3836f06ea037c4208d5b00be019c64a8e09085610a471f8e3123d646248dd8d331ca623546c2827d06120b6c14c828925762e2246ad18923d60de41b38375046209ec182914090830abc6f68111001a039c710884113323254010801d1b0a332c34c88d49333044403c811100c2382442089e902f60abc6f6800d01ce38842f485ef04ae332c0128d330fde26624f4c2af1bda039c4f48e2090830abc6f680e71c4221044f4c10b04ae02b2420c84102f604440738e210bd217bc4f48061130a38244ccce310b2226624f4cc9501ce38841578ded1082095c665808b1b5a044402389e8908336b41578ded0222011c00680e71c4201e464a8841199627de04589e9851205f2420d1eb11aa1a6411d417d82fa471a27cc4f9192a0abc6f6811101ce38844208d03025a019403182571ab6332c00e89e8908336b427c8c9503660abc6f68111008e039c71088411ab6019c70486b10a7e095c665810d247627dc44280ed145f1ca4114453f81ce3884099853f199521066d684f9192a044402380e71c422104085813319960a24482c01d2476022c0be8884908313e464a82af1bda044402380e71c4206cc12b8ccb003a043491d808b110a3f7c0be44f98366044402380e71c4217a42f7805d00c2017c09a89851a0636b47048d5b1c62164435885631dd22dc4517892b01c23d9a157c2af0222011c6d684f9192a008c4828e090d6221044f4c0e71c4236b464a8e0910ca38c40bd92c300d124166d684f9192a008c1578111008e039c710837906de01940338d030532356c144811300e2284c442813302fa022c6654865808e1ac413088419ab6018c92c8d028a874b344b344f99b5a0abc08880e71c420de42f4836f0bde0174030805f130a340c14c8e091ab638c42c882890ac62f82157c2af192a10dc20f80231c7e382427c8d850d0a04446d68d8500ce356c0328d03008e0de41b3827702260a242a18ccb01163d5c0be88c88a87044400680e71c4206c40db813301a513e608880671ab636b40328d03008e21040c3c289061e48cc0c342af82220184704841b1c62039c15740af815e2264444411581ce21a47104111800e039c7108133022238fc0738e2104ae37b433b81151c1244a472792bf003600c464a843709f20f94241813e89f3039c71082571bda40e44bb928684af00f42549114822b044471f80e71c4204fc2548ded083a039c710813f095237b424181111c7e04547b48c94822b19dc011811507c904fe1bc8367036206dc06a80d9007609da08ac023009e247c44780710226408c681411181ce38840da81b1036e06cc83881111c123254027800723d637b420f80230266408c68185070906044c038801913d227dc443803901d22e2c699411186f20d9c0d881b7046601bc13b81310062034a073c4e7022a044466580e706f20d9c13b812f0a85045664a825722ee340c024811501ce36140108111199604fc01e8417084a10f421d8e091c7e38c43458f0b07fa34cc2a292971ca5095e0db8111199604fc01e81b106f2039c1b3827701b6120c6c291771a06012408a802118be06ac1b78071110e221444490770e52239c48288651c1213e46d68299214a47641448e3f0cb2089415982b1088a082c15c83830752095c58d88fd0bfe22cc0e14865a2ee219209fc0e71b0a37b4342802f09ce17842f984b722ee340c0888ccb036206dc8c2810b231a3254218804900e2440444382552072036c01c8d33027e43246e78e31166306c40d98b30a31b0de41b381b1036e00c413b80daa30b139c2f085f3096e37b48bb8d0301ce36140888ccb0a86445412a8031192a0454218804922031a140179101041145de07381111996139c1bc836704ee04942a1c5f3036217840db80d901a600f425b40e78222332c0da81b7007600642a18e0910ca017464a8dad0a863824358804701ce044466581b3023e01dc442872904520a048aec125020921962648d028a87011c0738dad00c201940338c951a06356c08a85431bda008c144831f00e238fc4428729044a0c3c420c2311b9d150e033806500c232540238d03022a356c0738dad0222332c01d85431c7e1a948ef8dcf051225bc46c88dd11ce45ac158807104aa007c8a082f51a65150e6ad8d031b5a0de41b78375088a08c414c8dcf064a0a241878bc481cf36b42a1804710823254212843d086210ec8ae8e091c7e37b47188d5b00ca46246818d33022a007c11882b501ce373a420c54300c2382421182331c7d150e0888ccb02bb00ec95f411b824a4452088d1851b5a21048bb8c950236044468184e70136057471f8007009a019403182310a8505768bb8c95023600740268071110a43743948887132240e442081111a06139c2f985e1013612f40da8367036e06cc36086a51e3208ac6f6908920fe49c403280630a4a38242388d5b0a86) (ReplayFast.packedGroup 6 0x7432783ef1b52355c4ad8e4a8c9f1a74215925700e222148b590dd12fa1b2c36292a90f8e19d43278d411a9e3cc46b2464f8d3a45cc7748d911b7238ec6fc8e6723be15146ec82f724bd14fe6638cab1962335c215895a89af05f426b853f0c9e381227cc4f90cff0dd42f788270e89193e6798cbb000e158491d88850e5242946cd4561887a37f420b8437037a377229fc00709ae1a4c0be853f0d4610ac0378047001a001c1bc836f0532193c080801d194a32c44b784d9099223746678cbf12521b845c984050142330c2b08cd68c9f01ac03780690d4610ac02380ad036601c4442872921ba10142ae864f0cfe339a420d2a51a1d193e215806f008e02b4038888522d625f4394888720720dbc1bc8299001a1364327467f9ec235ea327c42b0992001c8528a291b3e1b8439392b3250643cc6da8da3104e2e4c3838d970906180633b83e48a7f01bc023800d015a001c6638cff003a0fbc03888850e5236a435889668a4f0a0427cc6e110721c9226bc06b04750f4e882806f001a0f4c21583ef85a6109470e43d39c0a32ec21e84371bfa37748a5892285a710ac214841f1c5a2e4c6f4428f99c213646c4417d80d605f411d41bb8882338a0bec36f00de01941bc829900ce011c00680ad00d6001c11f81bb1e8e0abc0be828f1a0e33fc67383d319dd0a3e147888522d61ca44be82bb12de464472142bb9b5236c49438d96855f11040de417d800e105c0de8101055e05f421b8d971a8e25bc46e916b056905f61578101198e355c6d48a0702f90abe67f843719dd06ee035806f047e0dbc03283790532019c02380ad03760abc67f843d19ed0abe157843d1a9e32fc6cf801d13ed0abe6638d571b52281c00e817d811605f20ddc06500ce011c0dd8cc71aae33fc6d48a07120906ee006804700ce019414981bb055e339c6838ca5003a161a157c28f099a221484b8db0852733dc6a78cbf1b3e0a3c00e808b1ae10a3e038923b187d09168198822837b129c83f41bb9e8e001a0bbcd9f051233da0a9c8732185045603d8108822312bc88a40e7801a00c403740a18d721c9a003c11101ce38840508c95089a38242328e3f0d46118c71881bb1bda001c6c28685082e06d40d98115122a40e486e89771dd2316c8a28d5b1cb21f6402f92451b9d045608880e71c42028464a84631c6206ec6f680071b0a1a140178417036a06c41f391830a4a34cc0198170814306ec6f680071b0a1a140178111082e039c7108c5f03560454704804f02ee042c0de8887110a45ac81c907721ba25f41f383e50c0209142cd84611c7e1a8c8a284052202082c31484770a221d4c47f920f127a028429b815310d509160dd8ded000e3614342802f0222105c0de888720720f9c292888521ba41dc08a8e0900d638c423791f31af2394c72c86890fca1ce42938780837b05dc08581151c12013c0dd8ded000e36140178111082e01c20bbc1b1036605dc71881fb01ce194c7104177822a382402781bb1bda001c6c2802f0222105c2f485ef0b3605dc6ad859100e6044403581150376166c2378e091bda105c4438885207243748f98d791dd2394c72c86a922c620e47274177822204540dd8e091bda001c6c28685082e317c0d58177048a36b20bbc1771a06018c8114177821a332c08a8e09009e06ec6f680071b0a1a140178111082e09fc699918321fe4a5208ac1bb1bda001c6c2802f0222105c1f78073022a34cc0038d85022206ec6f68685005e105c0d88887207241dc78b4115800e36140738e210222112c71f84491c6206ec6f68685005e105c8c191bf123e011c024888f1a064adc03b4007822a003401d8006822b06ec6f68111082e039c71081151c7e1194230844b192a38c47048023009e01cc6d6888510ca1ca433f4115837604440738e210bc217bc08a8c9508c605dc2a8924b01ce38840888115192a118c71881bb1bda113470486a30cee105c0da81b71a6600b48c1891521ba3ba46ad805f003105de08880e71c42045464a844d1c121a8c2318e31037637b41178dcf0fb205dc48e8d3282ef06d40d882ff02dd04560dd8ded0cee044420b80e71c4206d40d881b7004604547048449003238c402391bf1a6601cc443903907ce47cc29281771ca5045635181bb1bda19dc0888417037a045491d88850e52259c6d641158136044403586c103761004237804f0d4637b4011841701ce317c0d58d03022a042c038806f110e22148b580630e5243744be8d5b1b5a4abc94391530ace18a40c085d6837b013c0dd8ded0046044420b80e71c4206c40db81b3199606f4681812701aa120c1f281051b5a245413cc281145d06f60dd8ded0222105c0738c5f0356044c027802300e2221c44284d709a240e486e920f255d06ee0738e210376332c09982568377039c710811108b2325422a8e31055e34cc13c8d85036e06d4844801d0882382402784571c7e1a8c20b8c5f035606c40d98073110e221439490dd255e3ba4314855f1ab6018c6818dad021a022c2688d7b045221ac15d8293051e03b429f89e3037a06ec45742af84f2361402180e71c42044422c8c95003a1104704804f08aa38c422b8e3f082e06d40d8807322d625f44b88e530a9e05da13cc0e71c42044422c8c95003a0abc699804101ce38840888459192a00741578d3308ae38fc33c84411c12)))) (q (q (ReplayFast.packedGroup 6 0x49c34f8d9f009a4212314c11319ed15860ab8a4e8a6317cc2f485e10bde420c2818e24899f04940d9911084af047c03b817d04ae00ec01c803d099e06048b5897d0a6215848b5897d110e40e40038d970576346437086bb235a4aa46da86a10d1e36e439c866e8ac345ac4be91ee8a6335b44938d6884af133c0c0817d000e06d40db8257090612d408f86290ac201c4443888520721ca48688d9712de006403285308c5305f42678257023e18a42b080708c53001c25a8483110e45ac81c897d21a247bc6cb4561836a06dc023801884af0604267817d036206dc06d911504aa042c12b90a711a245ac038804d009204946734257a22a042c00381b70362036c1398d69009a1a94038888522d61ca44be896f21264aa412b44cf830205f40358007036206dc00d80230042007c08f81ab0d2212d44a483ff01b6110c12a82731afa34546b4854f1b1a1f4c7ad90fd04af14c414090f4835735b468f869304e6088417a823e830305f40358007036206dc0c081ab0036008c010801f09ae095c273811f099e12d497a827301a613560928204899f06c40db80db04e635b468a869112920ffc2a3847084af01ac00381b1036e14fc2b080db04e649e46b68d150d220ffc5c9854f1afa363444690f712e106ae0358007036206dc26784d50356042c06a811101a61e4c12a8273123e095c93c41ab89aa133c04d8007036206dc314804f00e2221c81c90770f26036c3278255214e06ac2b047938906180429f464f809e01c44428729110e41dc00381b1036e036c12a8273214e2232314c007036206dc6fe84af0222049c06d8cf304aa09cc0248d7300e2232c85344d5899e047c26a811f0136001c2f981b10bd217842f781b7207241dc327862921a2120c06d825504e6429c0d58d768c9f047c273806b000e17cc0d885e90bc217bc0db8691096a25241ff80db08e2151412a8273214e35dc6c6804f0d4619d478380708c53001c0d881b725ea3774101827301a6159e09284c90a61133e00386e1007a00ec31484cf0906159c81c86011bba14fc6b6811f24ad18a601d803d001a026c03585f30bd217842f782550ace40e483b90a71aee35b40d58113023e338496292788acf2ebc90944cf807600e401e809b0362036408584cf09ab221c5d78070899f001c83b84cf1a3e35b433c820b0e160b6c3478df4899f40e400381ab1a4646b4708868f0e1506ae33b81ab009e1a8c038888522d643744be84050ace2044409896a84af21dc853418182fa060408580070be617a42f085ef0226047c12b84cf21063894088800d2045133e35180070362133c29f911501b2006c01e803b04aa35b433c9072899f1a8c027809b035606cc01192870cee25dc4ba903921ba0f94202848309aa133c88a921f001a444462e4257800e06c47068dfd095e044412b80d9003600ec6ee82551ae64a1c84090a68baf095406d45678c521a8c33b899d07ca11dc90745618a7e06c40db853101aa036c0938273000514fe25784b51bc1135e2f981b10bd217842f781b71aee135c6ee4531836206dc67784d719c1140e093902289af12d41e9c27301b509e6026800d00364b3a0c0c181009a0de41b7829b02fa09e41e9800d003601c487c8be687a709e40268007036206dc1e984af0222036c09382731a0e362401083efa1f201c21e9c2791c1a17cc2f485e10bde06cc71284c922ba420a169c4b508d909e60268007036206dc8cd899b1bca237433b825522d601c400d80db095e12d42818de0830305f400381b1036e366c6d892571ad209cc01d80db095e131c6cf417d800e01bc056800d008e05f426b8063030209e416983d31962366c6a08db1003a1a8c26380711b3e22148b590dd12fa3ba415d8b931b450f4e03784d70302001c0be827905a6018c02380ad0d4a0f4c080801d003e32ec655853f199e329c89891df0cea32d43c98cd287a701bc02380ad00e222143949093051601bc02386a5015a018c6af901723be2cc46e942d380de011c0568cc71b52390c00e8cb684f301bc00683d304f20fbc7024279885615820c0c17d00de0034003853103020f4c16985611c09060626b80070dc201bc031817d008e02b413c81811976366c6a5801d00e22214394909322f60a040508e14830302b4037804702fa135c03180070dc214c413c800d0d4606046558cb10a7e477c0508cb501ee33ea0c0c0df036600740388887110a1ca486e81811a82424c1408bd883031a8c202862909ce001c3708713035645cc77485670c9e424c6bd8281030202846318e3b0bae2e4c6fc464f8e26001c95992811b7109e67028cc71b52355c00e86b112b601c4725888504f20282298c0070dc201bc26b806302fa14c4432864f1c0a36a46ab895b0142392a327c17d09ae14c40378063008e0034056864f11ba45ac49480710202007400f8cbb1956329c3f786a31dd2330a327c17d09ae14c443280070dc201bc03192070142193c6cd8d4b22f63852327c06f09ae018c023800d015a193a432c06f00c6011c14080f710d638146cd8865212521ae0378047015a21ac6638da9003a1ac479d486b80de011c056806b036221948498cb11a8248f400e8d6913d601c411f8885111228b44738d19056204ec9784865815a06c40d988d911ce07e4159c3d1056514c62988e1d085637f2327c0070a7e) (q (ReplayFast.packedGroup 6 0x19bc3cd920c89ab01bc02380ad051e05f40038cbb1022007403888850e5213522a2d0db00de011c056828f02fa001c2228cbb003a01c4442872909aa1acc43280631b36352c94091ed1c2913560238b2e851f06040be8007009e0a3c00e801f07a613540568101194e32fc8c48cc300ee221486e91c319ae1ad42639281199d1356003817d03020a3c1e98021004613540018d6d096a159c88a453f8e461c1c33f866e89ab001c0c0828f004606c40db827301b6034c25a84d50a7d0f4e0108023036206dc3c981011ada12bc1e9428f809e06040be8007036206dc3f7886b0a8a1e4c2578111024e036c085825504e60a3c88086828a8b21ac3f7837906de06cc14d915d0802281478e85451b3d21ae3f7800702fa1a1c37086b310d61c1c38484af04aa09cc43980070d661b84393828110ed08161028de08c53047c3144877800e12d42578483009e21dc08f8d9f0a7e1534800919290ef013c0389101110a365c394854c90e7013c0359279023e01c444287290e4e0a042a68d6890d705f435980070dc21fbc1bc836f0e4e0a640038181024a06c40db80d50e0a034a33fc8390cfd1fbe037800702fa1fbc43280630d661b8402780ad00e2221486e87290e4e1c8c140854d1a8245cc41c8db890cb1acc37090d69027022c85a47ef8fde013c0568071110a1ca40be8813009e02b4038888521ba1ca4037806310ca101443584c72336367c6a084610ac6368a435c04f015a01c4442806f10ca018c39484011b62405c6678d5f1156116c2308dd304622292432c6a90d6236c23f7c04f015a01c4442872900de05f400388110fde204c031903b098e4374394804f036636c46af86b11af610140c28a688fdf001c0be8811009e02b403888850e521fbc409c40114524b5c2a647ef86f20dbc0d987ee90231a1c37086b30cde1b6c391879b86ea17bc3cd91b70e89201e1f2902b04111fbe14d8bd88f27115c67145d78906175a341cb971be113e60929110830313e40c0800d00de001c0be86870d0600346cd8db11226282a27cc181001a01bc01e817d000e013427c92d90f26244c96b87ef110a1ca48cd82290d6238323f7c01b00e51e4e006806f0d0e1a0a27cc181001a01bc003817d0d0e01ac27c80c10f261a0e37086b30cde1a0c940867e8f27006c0068913140a1516026811300e22214394919b18ca40ea060c00d00de00ec34384af08c2030227cc00d00de00ec01e868700d6105c28384af018308dc40388950cd21c2c06084f88a0f141c20f84311bf9141e6ee84251bc113e6257850683030034037817d00d6001c0c0825723d2013435b803b007200f400d800d000e1a1c326854509f23454693811f00e24404443888504aa40e439491932336120c92a8d3489f300f4326804d0076006c0039295110e221481c872923361e4c08f84f921920f946be8e350906440412a925489f300ec00386590d0a08a46c4828109f11e4e00191e11c311cae8cd82290d5e398a27cc6870dc219bc27c86838e0e033c38445458c9a01340038d1f1ada378408f92950b0e4a5c4428df11bea1ca4370866f0e7237e43578967259e33ba298c9cb02ae270a13cc00d20dd06060c0817d001a01bc01d8039007a006c03580071b2e34646b4868504ae367c08f8077110e40e48c191e91b45095e35b800d00de00ec34381b50bd217bc0d9844b21321b6c11b87f1069a201c0cf85928357201c11b4181801a42c40bec06b000e05f40c08417129206ac21e8437175614fc12b803b0475095e00381b1036e044406d8d97024e095413986a519de35b44b380210e56429a0d5c18102fa001c20b89491bd210c470e81ab037704cc08841ab804600342988f771c86161c6d4418182fa06040d58de9004636a42a28e050376003429886b1009a01c413c9291110906ee0c08da9009a05f40d58de9004601ac00381bb04ae01c46c088870d2609cc1109039047e0bd417b8d2f235a391a2a2c1811b5201340be81ab1bd2008c00381b1036e151400680650376095c67f80711b02221c442827320721ca406d91d90c9f120c8b04545830205f40da81b70a8a360401d80188a8b01ac8f845318216044c8118cfe8577132467f4257835637a43428023000e06c40db81bb00e244044438255207248bc06d41bb8216047c0888e1c8357001c0d881b70d2200f425a894907fe036c88a825504e636046d48021021601ac0268071110e221483b87290412196434189670452391c67f82810a8a049c87a8470830305f40358007036206dc0c082570376006c0118021003e14fc0d580db07de09cc93c41bb84ae06040be80070a6206ec3f7817d0302095c29881bb000e06d40db82bb21120fbc0018e251b3e19e43c942bb9b2e193c0268cef02260aec03843ef8d22489a15dd2d7057506ee003853f001a011c032911507de042c0dd80711b2e43e4677453184ae06040be800706f206c41b781b707ba14c4006804700ca0a641f784af1e8e044406d810b04aa09cc038910111ca0aea1f7c3ef1b3d14c612b818102fa001c29887ef8a06367c02687ee8a070de41b78f470a060a623f7c6a50fdd0fbe67b811307dd1fbe003837906de3d1c96782988a6319dc1ee825702fa193c96b8531009248ac15dc88522d61ca44be9093057514c667385310f2701344cd464f80d6037c81185310216) (ReplayFast.packedGroup 6 0x46e8fb806e8143023c0da81b70236117423180e70142381470e8019022b017415d40a18142045414942b3836206dc1594293800e06c40db8293056709cc06940a181420a4e03e806e8143105c0038379036217a41b785ef036e04bc06980d504aa120c37e92bf00ba017c0be8299014216641968679030208161028ddc830300bc403411b811e01b400385131902324408d846d190a00f425a91150992060208dc6a300da144c20b845518fa046c03681878266144a08dc677000e12bc0d8811101b2006c01c803b04aa31b463a8101211e234483b853520fa25dc64e86c70d1e1f1c413811a8303049463440c1899231a2047c06d0182119c22d8c7d1902118420b80070d0e31dc5c686e10d66435c047823118ea00bc0c088c9122a04048e7919283031ac402d8729221608a2047c0070dc201b4233845b18fa144c20b81b1036e060404782730076049406941818a261a1c11b82732409023e63d8c75005e1a141be85f3036a0d9c2f483750bde0c0c64e82d711a241f41f391ad0a4a023c636411b805e1a148c983e7090614948cb40c1800e1f0c1bc836f0536030400680470236017496b8181030d0a3e056837906ce280c1198274830f02b403c8a188303001c060800d008e046c098805d00f205f60be85f30bd217842f78e251c1a1324841417d86f20dbc14d828e826304c4088411b80da001c0d881b70a26326463b8949233631f45c688d7095e41dc06d825504e631d4080c02f0d0a0822060c06d000e01bc95f803101822e32036c00702fa0604080806d0526105c3e1800703020404036817d05260acc08d828b030d0ace6cd841f084a365c5c98d9e85274b643c992de830f001c0c0810100da046c1bc836f0536105c0be806b030e141c4a4918900de02b4023828f026e018c15988dd22d60a4c00e801f194d0ace8cd903b084a366a149c97f084a0ad46a5428f8366041478e8a0509b237f20c3c10100da001c0be81810f260a3c08d8187083e366c026919b11b2239c15983e2851f042c08880ac830f06c40d992b51cbd046e706841f084a10a46f88e25172638d2036c101082e05f4035800706f20dbc35b811b00de02b4023806700ca0a6414992d7030e04dc206828f07a601b4712843b1c6901b6035813706de0de414c806f008e02b41ba919b11ba45ac03683251422133c2668d4f061e3712267ccdb061e33aa036c06f008e02b411892c700d90f4e96b828f06de0dd42bd832f14221cac46b88d922be0f4c2f985e90bc217bc66790831abe007440943d3836206cc3558bee851f367c67384cd1b61061e0c0800702fa1adc08084170d0e1e4c36d81871b2e10d44008da2830f05f40808181023602b4037806700ca001c1b7837905320a4c3c983d30d0e1adc20b86db051e011c2f485ef1002061c3f885930819061e0c384350b0e37c20c3cd53030e37221f1c1b103661e12147cce70b0e341a08dc101082e05f408d804720dd046e08d823580ca133a08dc00702fa0de41b78299052606040808417000e25240be8235233a046a11ac00700460f4c6f08cef099a37c208dc101082e001c4a4811b177e193448c823508621334677423599ee353c0c38b311b89046e0038181037504060c0800702fa1a1c1bc81b506de06dc08083d302361adc2258f3705321b6c7a38019008e019c0dd836f06f20a6496b8375015a01c444388850e52226c11a919b1962339c6a0881310060c945e242358be617a42f085ef199e36c4841913f1abd046e003817d030204041e98793051e1a1c6ee811b00de02b40238071110e221481c87291b36466c70686e10d661c8c33787270cfe0a04383864f0451046e00381b1036e12bc088812701b6042c6798273009213546b94101851e08d46fe811f02020604003817d036206dc6cd804d0236080c13984d70462036c0118dc1090601c4443888520721ca41f183e5221a1494340919e823708d41478d9b009a37f408f81010302001c0be8d73004201c444287292336383437086b309aa377425a811b21ad13560108071110e40e40d881b72202175c8c94235830206dc0da8019020205f400391b303020de40d8836f036e011c03380650c520a6414992d7046a09cc11880db090614fc0118071110e221481c872907c61354292883e8a7f351c6cb8df11b7a1aac8ef44d580460f9432c8681045236d2149c6b7240d08d63148293046a378481d802325990a4e0d881b71b1237c4010910100e2095444380db2072466211ac1b1036e08d412a80db09060a4c8cd88dd22d601c4266802319dd0a4e6b48d9700424b848c942359bca35a48808d9682030a3c0c0800702fa1a1c03780ad0526135429f8065046a04048829255114a28ec652453f851e01bc05684d5008e001c0be86871976007403888850e52366c8cd8e0d0dc21acc29f410183020a3c03780ad05261354023800702fa1a1c035837906de019c0328235053204dc0808071110e08c42a28cb1195632940c38cb48a8b0dd41b78325036615146cb8d4119ce122404589f91e9a288a2a2c6830a8a351c2b38cda8d0736f46758567891228522a2c36f06ea0cc41878187064a33bc2448a228527011c6fe8cbf00ce019400e8d9f1a9e0a4c67b81871b89135686d806f015a001c0be868700d60de41b7854509aa1adc0328299026e284c96b86e10e4a))) (q (q (ReplayFast.packedGroup 6 0x1ed448c4a0781fa0a72502c47b08fa094a4fcc3cd102e1ed43d789f79db60dfa4f4c03b2275278e106823a93970b0c1bf499d81c207524ccc8690611265e30a81cc930b447c4c2806508e1261602e911e92ff00f41ff496f802e069239fc73f0cdd259602e820492ab038c31881d485cf0b9c1bf493d8c760f3c421492782d60732491c7210cdd247e173827c92331ebc3374913849a3dca43bc5c110ed24161d48ff891f722041ea48e58c5a075246ac3ad03a9232e1d080d104f5230e38f8f72915f0e84068900291530614452c62d03a522562f584b6911b0854120488b8c163e7243bc3eb0aad21ce3cf832690d70854337486986e609f2432c2eb04f91e7e3cf87a90cdd210610a8238907f08341204825849209da409c80f132d06ae20e81aa82131fdc0844811886a41aa403c6a500111fc621490f28fdf1a8c4ce47c3885e0c7a2b0c7710ac10dbe310836e818319d406045018552140224ac4eb09290ad600f82b48f4318cc73b479b87363c8a260c43f09811e4e02c8f4a8f0b00bc847472b8b562b62374c05323b117a61c785e88a8b18cc2a24513876a144a149c39305251a0e01791928a9b016c2a646818c063f5a33fc43523e5196601691ac8c9f0104785464d80b245ca0ddc6930375061e177818682fb1a540be445f88be3aba314c043228117ce0bd85928bdf0f3439090188bd3182495545d78c120f547fb92aa8acf05a40e64561857e05ac47d4545877620ca29fc3930c1622d47e881c1104a2532293c17b216d144e315888a8a0f18147ce45038c663f344db81d3062620ca12bc60904ad135e312864489ab0e6c0d880c51242177c0e644cf8c4217fc32244b1998a330c2fa443b9186074a1f7c08b171d0f8e32283d3a15e20ca1b7c59d1fdd0d8e1e2829885af0dcc1b182bb841a09da159c39b12ca0c0a14ac387125d0a4e30581c2851f010489e8fa684f318f40ff4257814e070a11ac7a123ad08161e7906c837700ec1398220836f127c25885f48357008c33b86a300e626944438885207243741f3859f255d06a6092917e834318c482a81d0830f050c94d4181809a424a0bec0411dad05de02f908c826315ec3df411b8d761c8a088c68f232d042641380e78ca22162060c6a10f921b1a047c3eb08e501b63e986c68037018c0d44007800e0de41b7806d011e039c6348109190a006c0608c810d6e0a64266920719310306047806d0212321407380c08037006c036808f191604246428c910872039c63481170a26001c0d881b7022231dc144831f214a31f446c84b511ce036c12a82b08223322c6428c910872144c01e8c7d063e31da084c0e706f20dbc14c810900da023c0738c690036322c0038c770512014c0888c810a9a2374494811b1922109c26c91c319324a94650411b80da023c003801b191604240738c6918ee014c0888c8109b2225c64c411198ee144c1f7850318fa326408d81111921046e33b8433133504460da81b704ae0062084c08f00da144c003800d0375039e036808f0a26001c073800d0212049c088410980da023c07380651902006c645806318e231dc3588047000e321421084c71e96256c64c892b1942450c35c85270a99039e036808f0a2606cc888806d011e0494289408f811e01e4084408f81ce4afc03e801b011e01bc056836f06f2017414c89c9023601840038a0713a22c4c58f8177084610e4700411b811e01bc03085e90bde006c02f8591000e2044119806f00c201741b78379053202b496b828f1426285c20181a0811f039c00d80070bd217bc09882b31292023c95f806100ba017c2c8832d02362c4c359817c823706dc0d880d304aa445424181150409023e073808f010d04563428180811f039c88a8007036e06c406986fd0262018402e90d702f9006e00d808f00c2114408d40a181921c1a00dc08f00da006c2218c7d089e324420b8c770d4a0c7c9548c6912ea019439480a10d7643d420a82810afa08a402b8c7081430194489401b80da0284289812500da001c050801b1922061c642811518d1006e03680a10a26001c4a4801b02662eaa050c01b00da144c0038949011e06ac64880a1175506ae28986870d6e09e415981ab0db5006e0368513011e001c00d8c91046a31a428980a1190a045614a84cd1931006e03680070a26252463e808f0d82006c08a8c77024a0c7c634401b8cee003400d8977250e1b1464c86a112aa15ec650411580da144c15d8006811f01b41498513011e02860998868811f0a4c03680a1022a001c28989491fda31f433b8c810d46023c642899d12ee0b5c00dd077207219dc0d8801b007200ec1f38c6d18ea158410542d780da144c00384c918d2049415dc2b304750a4e050811b130a039c08a80a1000e0de41b3836f06ea06cc02e82990576366c6fe8cf3214a0a2408b88d90526239c37482b10d224604874894904aa06842a38221045e0c1215dc115130a0dbc1bc805d053217a42f9805f000e17842f782bb19ee339c66d8423098e256c42090828577028408a898506de0de402e829900be011c0738007036206dc0d982bb052601e405681171292034c06a82b31bc2095424180030cee060215dc007083a108c6f08d9f1a9e1a448748949214a151c65f88d72266349a149c07918010456047806d192226140478e0500da32440508e1d022a) (ReplayFast.packedGroup 6 0x43e61a68fb085c3053417050f7918223b41704c81878a0eec3198fb119020c9a479d01f0dc2402a18ec2b90752398c479831ca1a3083c86850f587460dfa7f1c34d064d0b6e16d8fe2a1d3184425f90e9097943ce04b8480a1df005c00a81029fdf1e8c7f750e987d6142a86dc6110bea12842ac50d78dda08b239ec73d0ef943460678274a193396c48547438e86147c1654f07877e0e5c78350c38f1a360285bc2c7064d42d61e28cc4a1630f1480c4de1875e378284cc5210e89425e3f587f70e89424e40c82c906fd423e00b80d4a10f3f344db8c76a10b004488b408f8db21704047508187023fb2836c2110f0141ae8b1823ea0af1da447c4f379fc625340a68f36a0ab399c806868093830e4c4dd89c12077394c47d502b88ee13b42705023841e033c116501780620352805c6630e49400616283289fdf16d48c34fed875e3f7e19c83d49faf24244db8f7484bf097c47e4fb5847e49cc14e4f998e721ef2653c3c9194d3dfe35b866e9eef00340814d57878e355a7b3c73924be1ef27b0c363053a3d6e1b990ee9eaf016c438854c9e9b1b6411f4f4b878a0d247a588c7137e151478987870e26462a7a5c349077618cc70e81d31e8f037c0bd92509e6f1d1c6b64b3183a205ec1958fb110722cc2729c3931ca5025614b80949e47063419581d706c53c760a7815510e93c5e3ae899e9e173f344db83d906e631da783c2491cb626ec4608c769daf37d42f590be9d5f22f44da8ffa9cef142c00142db85b62532733c38b0c0a055c0e04e6387520f5272dc3930c1622d47e88e5a98ef0eec63b48a9876622a272fc7511755396e149900b1045395e3058e571f3139660a382ca91df22d40e042dd916e23bc16e4e53916a3f447f18e4f85b22532725c6890ef91db63b6866e9c8f00ec01c83009b03360448449238e3e248a665ce2d1996035a721c00d02e138fe1cf92631c770c1401f83029c6b49cc11f4e31806608da716c013001a035a281c3b50a0622ca712c6330776074a710c39f0eee184c4164e1d877645f270cc3f502da410a70ac611097e17ac2ac4e11936e3e62706c6b924fa0062704c24f01763c82702c68d0d120c1a436c3af0c5e0f5445d886c9c031c4c6fec0df053937e62d985171beb0fac8214197832e3ec26f8c68f0e1137b60b3821f843e0c1a6f4c0e30f4137860af88349bbb3ec4031829c9bb318dc4214dd38d261c226e7c7131061372615f876f10e5371640d91fe9b83145c2d98dbd8c220fac2a84d15936e345440783b3035e3f344db917d062e037c47e8243053d36e60cb8191003125561d98954862f0ed43198545062e074a4e5c819139536d601c803b060d36c63089086812b025491b4dad92ca021a5dfc619073a2efa6d4c8b51f39368e28b85590aaa16cc4a44d9f8a3e17d264cc39d02ce32626cdc7771635365e3b88b1a9b131dc430a8d8887b318cc1dd8fcd136e0f626c8c3010d2e0c126c6c0670349330e1e38cc290d705ac58d8307058621aa6c4c16b1ad92fbe5f788c09b0b25dc3614837937e20da6c0c9b70a8935f610a83029ae7066c6794d7182ca0c126b6c5b51fa535a631c81e29acb1e941944d5f9fc225326adc611096d355e31c819b03c5354e35e87bc9a9f05ec3db8f7097572eac4454d4b8bda177c2a94cef8d6633ba6a3cff707a935063c78511087718b421d4d35820e1afa699c3cd10c1269e31789a69a5f017414c4d27847208dc36880869a470e6c10c8cb499031e1c0bd8c809a3f029c0df4d198726095a68ac7131e25343e3c587a09a0f0e4c7f14d038a3a1e743af8a2c99ff1fd442c4cfb902e216267bc41d1d2133161dd8cc499e70afc192496580be259266bc09b19ad31d61c9860b18e9067e02f819e99df1ad44214ceb8fd61efa673c37f0be20262671c6b50f79148e29185f498fb18b41dd8513030a31f2670c3b91ee9336e175837e99af21fc1494cd3857e1e941934ccf80be0692662c2490532406406f8713198a45f2159c21b0565332e00881a484ff00bc13f4cc780660c1a662cfcb1e25330e0cb832499430f346504cbf8dfa19ba65dc10b03fd32de1e58fe4996b032c13a49278c2a249a658c6070916208a655c3871041329e3db884290d30e6c4348300994b08341164ca18e421c7c50a4c9d8ede08541834c9984260c0264ac82706093246413830699170e1412b4c858c5e396a0afc8fb1381056e2048594800b057c002815a9903151463ecfcb03a50f662a283d903a531ee2ed85eb097d31961d78c6498ef3c4c82b917c98eb208c806829291e31bb44784c718bb23ed2636c81b049a0dfa634c39b04361dbc181499d8c662672632c9a9136a318e28188fa941703445054c5f8136426a62ec2b711f930fe1db81d497df3f444114be7836a0b047f24be18c160e4c5d581c097b31b4c3b78808947703f451d4bbf82ce47f25d7c0e1076e23925d5d00d12992e5e3e48152971f07240688f7e971b14fc4604b8b8c3a17d25c4c77b06092dc60b0816700312cc61b9829a965f1d1c3ee4b1b873a44aa589c39b06e60bac13a4ad982d60802534c37306ca0c0a51dc0fb003128be23884a708dd28b6161874482a7054c32c4a29897e115425e4a23873605ac30a81cd04e60c1a50cc7a32579285e1608018942b3f94161866e912b18441f588950aa1282e30c81cc9233)) (q (ReplayFast.packedGroup 6 0x4ac43f7898d0f8e3dac0158e3d1c56042473452c9902a205c6e18dbf256219dc3e387ef1b8e195c42c46a38d461a946ce52c78d721c92962c817020d4b066ce8d991b761f3c95851719036206434c866f0d3a1ae48b88d951b761f3c3655171a58245c4961cddb0f9a1b2a960d2c100b64b0c6e58ddb230203046eb52c39e3e4b0c4d68e3ca58746044d68e68a583370c7018f1f2302384a95dc37b06e20a6c95d8dc31b3a383c35590a9250e3c7c3ec8ddf1c26460470152bb8d464aec6ea8db300123c7c7288e61258237cc8c091711c6d4b0640b867723821fbc71b81091c4d4aee351881721524a1c36286730cea4aec95a8dbf1bde1f642638de70212378a95dd2bb098e0a2c6e887d9257a11745f14dd19ba22c7c6e352bd9c662c7c70d52bb9b2a36dc3ec91811b4d44c695c8cf519d244c468452b98e5242946d984d91b394ade7038deb083e324a95ac6770cea37da87dc05b21f54ace029828921f53ace1328eb2a56319dc20e9144943f1acc11d42eb85d6287a955c7e52271054e16c8152a54b18447b2cf650ab143ee35290fa906f18cc1dc89890e36231c41b4ca1902e3282576c3c515d94a5e07184f1232d4a5645a8fd1120e05e60bc894ca5230cdc731528f804619f41f3528587363f94636872691b3017c73e48998dd202c444c88d8803704b40eb801aa5070074942520f809a01c2884c6b12211057e0af900495ab18949079004946b17ac2ee855089e72b5451884f314694a065778aff0b4e2b6a1e9c62507a549fe30885509c8700547215279a06e190a7e9c60d0b623f4a4ccc39b041a266248fc39b06e6247a939d2a70e0e206c93f526b8c4a0e1c1d7864712ba257c4b489b71fa22204802882107aa1e1c3a38331101149763b59212a4b317fc4e152578df23dca926c6ff0ee620b27bac3bb1ee93f7e1c08fdea48b18842d186448b7316e40fd512f8716070284cc3b907c53c8e1a48f2299a70d1c6694d1f8c12347a0d5c04f035532163f1912e918709444614561877232121bcc39d0ac10b26164909886cf0de400386ed06ce09ea4d5c05b13553ff63678ffc9163016c4584f3180b63cc28e3c39d16e2285c1844d47870a351a849c1b521250ace34482b29f1318947c486449d3b15f49474e8d9f2e471c746842f1d3948fe2498a74929f16ac4a7523d8722208291cc01702e148de1c781c29a8f351c0e14b7f8c4a189c3108b7ea4671a541ff50e18c4e4382806d00d12ad3f2629f829306e63f22917c2c30eca1d124d0c3ad134130fe0708c3e9cdb044c08781171cd9488e4af86469cd7047c08e8e6aa443004c00680d2a37f46fc3234ea5961216ac56f4e6f9cde39cc08c8ea492ff12d44bf51f1a3e227425a7cb4f243e047c739521f969e3bea749cf971d1a3a4c74e4e6f821e044c7375213873e20b2907cb5d137d0f4e1e986469f133e244ae520b8c4a4012902c0170022035a901c2c3133d05160a28170a403186c41651ffa4e211b28fec3af1025249e1ce8926a3a7474c4e84f358a363cd22ebc38f0bad47e60b883069f470e140e14f97a3f23e5c20f8fa29d27107474951f9885610dc7c651f5a2de12ea8f9cdb5224d47c62d089d6a30b0e745b88a1723093afe13282631d7d2b5627a84f715a947be344868d060547b62fc9260a3d719d44cd51e9869e2172612c5fd0bf230928f2cac90b3a2b2a8f1caf30b3a2bea59ac5ff0bf617e459a4b198a7e2c624f2d26113c947861cf926310590f8e31283e28a470b0429151df8ff20c22291c3770586148a8ecc39d142e2dc418251d78c4e220c0e851d38b562772022c2130089036e72380daa39f030c00c4f3585823cd258ac6631629469e31391a703a147263bc8302966f17f42ff85fb166d03fe007800d01fd3ce679c89dc9ae31d946b84b3d8bfa17fc2fc8b3c90870d8442151c79f363ea42158e9492ff1a444bf47af87921ebc85b51bfa092074a57cc627234e074a576c919108527d62d48a5285e327d42d185a915d90b9e17882e68faf205c15f87d693eb2be42ce8af093e727cc4fa51bb86e60d9418451b98c7a08028d9c06319e52dd62fe85fb16e946be1ce81b1235b285c1bf4b5d920e191a5a7c113022e3a524facb4f16ba0a9c4fa51a98cd6198c3bd519f94e216a45365199852a0e1c7fc49f393e62d3415489f093e70a9415589f2a32f189c1d691938c8e41240ea5191803a04642a0518d9f9e0752621c5fd0bf617e46215189818a07fa8c2c1cd0032176c0a55183959216a4567515d8c4e0eb48d74cbb8c7a32ea395c72b15f2168456e4ef1860a1ce45c4cd9117113ade48385cc9d0f0aac53b4c779de23a1c0868eb692df004c4b7476d936e3f3412483c518ed1d763ae876ca1af06cc8ae81e296a30e4c45a8fd105262d4404d90d685c31d1c17051038d0e407a260c181220613028bfc6970ef945f61a6818d06c545de34b8782a2bb45041bf401ba2ba006a8b9c30f1da532761a98c9ca2c71a1c11c4cb5841e32d28a0c3232281458601891169eef003c7bb515d802e005407f473f8e7e17d28a0c147227f1d04165502b8c5e03948154a0b8742282a2b3c6150742032c2b3499d87722672899c639230d3c2e1e28f0aa25700fc13a50f9858a43e2885d1e3044d44161c38822a1ff1e7428e858ea1cb1af4872502b8e3640aa87ec6930471) (ReplayFast.packedGroup 6 0x2aea209c06108a22f1414688a719d1088e27280611036206472e866f1b321a5c6db87d5044636ec18987310f3215742b2841308a2369a111c819102e1f147f3855d0445139640d8819102e1a743508e5d0cde36ec6cc86970f8a1ef47f38db70aba1f1c111cda70a5a16ba078c22f001225dc81c80f10d3a1a9432f86a281e3158c3948819102e088c07890a5045208ac140830d0b2e139435e865d8b1a1f12272d0dd0e52466c115830d04520a0485285f11032179c2ef88170bda19743e286b909ca420a32ec55d080a139467a4597861a08bc2cb84e519d9165e2b18729221a139468840f1844608bc2b190dd06e20ddc0788d9d080a157432e8735064e165a39ac81b06f60dc440b86b922e21cb232ed2b9214633a22cbc1771a3636741178d950ac600244bb898f2072437401a8dbb2386369c4b781a30b2e021422e84631b3236840168f1910ce18046598daf090609cc06b4597806a43642cb8d990cee00b41f3852503da170a2cbc7cf22de46042928db70cea1cc416c875881e308bc6ca82230ac600244bd906112ee40e444d803506e20ddc32e83271b761f3c32f866301e2346c39a8d99088e165c29283b10aba15f42d78da68e6b24744d68da681e31aec6d9805f02ee412c9508407039e0224043810b01e233a414680ee8cbf0ddc1b8822f0cba0c9c01a881b1032177c2f68e5d0cde366434b82151b6e196468d8177028215f446f465d903617c41be85e70bbe1af47f3894b21ca39746d3844d0d261a5c6cc8da11b5e2f7c6db4223845e158c004897720721ca440d85f110320df42f385df102e0004111865d0d7a3f9c2c6894b21ca39743e280850d2e0c3432f8da71b3246546db465fa14a089c140897319fa33c48ca8d0c8cbb088c000822f0ac600244bb90390e52206c40b865d00b6197c39a880b05164b1c707480b844e0c34272473586f620641b8881705020a6c11386b9061a39743e28ddf0afe19dc1f38e030a4a24e48ca8d2520ce384a32ec22306f60dc432e829b0d72206c40b87228cbb367402a818919d1088e11785630e52088c32e865f1b3a0154674465fa14a016c67a465d86ee0dc4193812911a513a66d0805b1bfd088e1bb8371045e0c9c1bd822305060a6c272c129130d0a0e1bb8371045e0c9c8ea808511a5088e141822f0ac61ca401a837b06e20a6411184e5214a34441888cec89cb33a42728da1089a2362272c117152602144e44223844613a2141c37706e208bc19380010ac61ca440d837b102e0a0c14c84e509d2429414582871a1113a640d881719d20a341438db289cb089c5e28ce9089a02146d0811714210a0e1bb8371045e0c9c2b1800912ee40e4394881b06f62064141822709ca0a6c35d91d509d219bc2268d990d2636844338dae89cb13945e242839036205c14082831b760a2c73282878d761cb2141c28106ee0dc41178327135a205c143828309ca475460a871b1b6513960428986850f1f3c3e68dca850708bc2b1828b05020ddc1b8832700be265414180851036206440b810312de157420387990cde1cb439886971cc10a0e119822f0ac60a0c143828b06ee0dc419389ad01be10040048977113a26544058815102e47546098c15182231844048747076218bc2b0855d137626f43cc8fd110fa197c32e873509ca22442e8847707221bdc40f49ad88a245d22b1c975122a08bc119803506e20ddc0048dcd1b5626b4703805b0ac61e1c873895b221a0c9c7178d5911ba24a4884855d0346075c68084c91c3e118c46c50219036206472e866f1bd61a5c32c8e488ac708cc1178975001224544d68e071c9a40842b186b91cba442c8e045639b561ac402d822911ba24a48848dcd06f60dc41bb829b1c8a13642638d011c3e04ac08281d7064a35642b1830f1c5e118c5e251c1903620643375171a1460a62885c233045e25d40048deb1b5624544d68e070d62016c810822911ba24a4884855d1c9a00d440c83710bbe205c1bb85ed0cc61a5c10a87bb0f8a392419286591a6205040ba87eb0aa140861198e4d1b56206c40b828105164b1c7224e5d9036206434c866e97bf19ec296848707c126b61198dab045e206c1bd85f106fa179c1b885df0bda04246f589ad1c9a43947f386710d261a5c1088e2f0aa23904724852d232a0f840148483090e332470f9169089a0a64680828917bd26b6119822f1b56373440d881906e2205c1bb87870d5e0c44193811b0cde19c434986971c8239243e58731135a391472e8f1f85021cb272ecdab06221abc030822711b624dc90d8798935b0a2c36f910a823736ac188837b06e21aec14d8d2b1c8904266d58dcd10360dec2f8881906fa179c1b885df06ee1a6422390e50cde393419386bb06220a6c722828b1789002640d85f110320df42f385df0212002434c90e50cde1a7408d8f1f0d961f643e78e3d230239a208dcddb258603046e591811bad002640d8817001236fc943811b1ba9002640d85f110320df42f385df00124394337869d0d7626b46f98dfb0f9e42a24d6c677250e1b1c3e78e64931b39449438dee80131a4c34b80090d4a40846db400980123c7c72a41099036205c95d91710d464b1414092c90212406c960410982124aa46ef41099032205c02d854d11ba24a4884855d02121b2c4d687c71cba37ea084c05b1e3e002440b86772382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37cc1458bce867f206440a88170f8e1f543de87bf1bee198c2ae877b229e1524690411b8d460ddc1b883251032205440b8dc31b3a35346ef84c30cee1ca44ba811b0aba453c69286c30f8e1f543de8e130cc615243bd4029821201640048417045e08cc2f385ed00521a8c2cc833f09d213942cb85af1b8636746a68ddf0f9e130c33b91788b5f105c20e8d491b3236fc261830f0ad61f3c32988db229e170c49b8d210f3215243988df68b2f385c20e8dfa89d3179c2f6859922de4604292854709d2376c6dd8d671a7a46f473444e986d20ddc18286a306e20c942748d951a8a370c68e8dd702761f2445844e98d4613a46a18d9d1a3636dc189856b05b22fea274c7cf062213a46b18d131a9a19d416c8731132635ea274c7cf0986236c49b84e90ad6384c8de8d2489d30c4440a914f183a2fec3cc874b1a750cfe2f385ed0b321a8c1bb8371064a105c19d833f1c0645bc6e18d9d1a9a385c274830f0aca453c60d8d250a9e2022014c1090012105c2f385ed00522e8a143c4330872378a095c28b179100a60848059001208bc0958061082e00d440d837b0be20dc440b83770bda47dc04381290532026400c813902960ec401482870b2d00a62178d511b42371c6608cf900ae130c014808b10e1165e6f18cf1099a37ca1d8c6990c9d04ae0308009082e1ff2084c009082e042409582838afa0ec2095c009082e04244a5805f00b208bc1418597082e16bc2199129025516be1bb8371064e369c6e58e3d06221f3c60f45978506002420b8109129601641178233103620643e388090d2e19bc34e86bb025610cc2cb412b86f60dc414d8377064e37ec6cc8dbf025637ca2cbcda71b9638f471b8de706220a2c33b9179044d0a0e1bb8371045e002420b810912960c9c1bd8e5d0d760a6c1418da71b9638f40958e368507042472e86bb0012105c01a822f1296016421c88d90505158e40a881710b513a63e687d91bb5104e5da8bf1054a309a141c37b06e20a6c1bb83271c5636846e38e2702570c44695410980b200241178035021204ac1418e03087237fa095c0350012105c46c4109882e00d4095841322de43642bf85470211104e20b84e88257105c01a837106ee04ac19381770826436408484e991b213962728423085e377a272cdff083a378a084c6a3082e00d41bd836906ee1a648b783fb230214941828221019209ec3768b1f09ca108c71581091ba213a46d08d291c520c443e7873104560b644c944e586d20ddc1828371064e370c6ce8e171a4a384c1888f2e88271a8c20b803506760cfc701843911b237fa19fc4270846369c6e58e3d257a016c3e7910d044719cc8bc412b82560cec1118e5c86770cec20e84271bcd0cee70184331bbd088e20b803506f60da41b885df0bda198c35c829b0506380c111843308721ea46ef8dff02ee45bc58f92150aaa09ec3b882208507105c213842311b2386a111cdc31b3a380c70787d905162fc2095c4170fd646d208dc81719d504263398675256a38a458f8e5480b3002411980590212105c01a805f1c0e23640438e1f025213246804109846636ac02c8e070d6208bc6e68009082e00d41bd85e706e2205440b8377064a35642ad830f11ba24a408482991a02078c1448b5b17a22f4c1dd811b07a204ac5e591210bfa088c2cd84d91f11088e2fe8e2f084249aa095c6570caa387c3c98e2e823708cc6d5822f1b9a3564187837106f600d4004841700b2381c1bb83250ab6236c84581090532205c680828917a6179c0f18b5b0c660eec40a8bd106d204ac724811b179e1d443e5874f177620cc5e38b1b163226ea095c819102a0cec8bf811b8f8e0cfa084c05d114d0166119800900c2105c01a88a706e2018420b803506f60a640788e7d00b103c640d8817050d016670f8d01099a3912004c22f04660dc41bb85630e5200246e68dab00b235640848e0701e23f9c2288e4d064e046c74e4109801208cc2b18729045e37346d580591ab2437440b805b0d6215346bd910923361ba4140830d0b2e15748d28e4481e3002411985630e5208bc6e68dab00b2356440c881701e2340414480530dd20894886869d061a197472640f1846608bc00481090ac61ca46e68dab00b2356440d837b0be20df42f383710bbe03c414d8e450d560a2c113812b06224394726412b9bd638bc2ef85ed0d2e39242a8852d17d503c6820828280b3206c40b805711560c3c8cd869d044a3c7c72240098ac64374394822f10360dc440b8377001225dc81c80f1064a016435290a5044604ac40c85e7102e17b46a28cdd1aaa01742098d6709ca35342c8805b0f8a466c35c8d6089cb206c2f8837d0bce177c35e90e51cba1a4c34b8d491aba358c5ef8d51089a4522209cd550bce17b43c3831121ce164c1138d4d051641ec6b04223a14a1a941118d4519ba104c6b383111af6089c6a6828b08a247546b04413902e3f9c6a6805b0a9a44248cd82810aba46946b042238d4a206c40b812b80ae22ac8bd8229233637546ed8281258d01661bb8371045e03c4192856321ba00d440c88171a86088c3518d9d1dd201643268da7080a36ec2ae87c50d724ae46d98ce9098e01746d0812b08c6021a111c0f11a8608bc6ca837706e20c942b1800912f641844ca803506f6179c2f682230d7a1aec6dd829b1b660c4c2098da70b26) (q (ReplayFast.packedGroup 6 0x3934357822904560a04186872d0d76381c2c3892b111e1e4c90745878b0e4422112c81b1032205c35c90090e5a0c341124073805208c46ac8deb0b5e085c0ac8dab0012324c40c85df102e17b41ed807305ee0d1417a8e49201234c42ac8e4d0a6a0c6c55c4073804636ac026881b06e2205c1bb835700e60c3419788850d721ca43968225850208922d7c425042e00a41188009192636ac0268e45233623748b585af255a37aa2d7cdab009a39148cd88dd22d64a0c664803b12521aac34c8341244e38bc70384d91dd234046ac852f0eb1109610b8029046200246498dab009a387c08f84251c8a466c46e8de522d609540388023003e37ac69884b385ea18a2212c0290462002470f821702b236ac21284b300ca1aec8ea84151cba11cc2db84fb87b64482259c2310012381c2598e5d023613ec72644b38462381c35880091926387c08f804d0d7239344ad8d5909f6010c297920f096622122c3c55d0a970c348c7452f80c6007400f8cc9224a34c227dce070d62324c70f811f009a205c6f5846d0046483c798888518761ca486e822b0f2a4422212c81b06f60dc440b82991a021cb426486bb1c0d085e01482310012324c6d5837b06e2105c10b8deb256e10c421a8e1f1c5e0a0c14d8e45051636ac1b8837713022e646ac832f1c9a0c6c5e6428390360dec1b888170d76475414c872c842f105c01482310012324c6d5837b06d21a6472e916f20fe1a7424182170506381c21484251c5e387c2a39215037a33242d78e4104f6099c44c86291a020d141f2c12d11a50a0e8b78029046236ac0048c930bbe17b432f862905ee0bd41418554842f397434c8159005208c46d5881b06f617c41be85e706e2177c1bb8d59042e381c87286bb065e393414d8e45063634aa10bc41722de010c118800919260dec40c8369102e10a42128e2f1c3e0d045c98547199209ec69885af023218a48a683450b0e39348048e4482b300a41188dab0012324c1bd836906a6193c6ac8159042e37ac02186290cbe381c21484251c5e387c130c341172609ea10bc6a3192505661a9835504620024649804d103620640ac84fb1bd6008c0388887110a40e4394919b1c8a098470386bb0cde19c4349869724120f947208e490a4a14b42438e2f1c3e152c8108217002a05d4698426192b6098472687f31c5d13ee314865f1c0e256c3f68e4c82b3042c08f81130232387c6808cc901220564011801f1bd634c425491da82b306ec720803b012201cc443903913221c5c698813b09f606e40ac85250a5e37ac25492708a5f1964297879889f734c488b82010952194c27d8deb1c5e352c4084717a3b6071c25481731bd61494947464f80520d341a982311b56002464987171bd6008c3e287350f9e193c90781130f263402327c0091926013440d8819110e221481c87292336391435d866f204219c410b8d310c9e48223e7c431086a387c717857d12b23634331801104411cd6004802904620d3464983530e2e1f146f580231b56013440d837b10320dc4108866f0d760a6c722919b11ba45ac39a920f0d4710d435147358216044c39a47c5992637ac0118dab1c0e4adc35887590f8a3404374811311ba45ac90747c58d62008c026881700c61e4c9078887110a40e439490dd04524424140855d234a42347268d311af219643ccce2f0ffe39223c9c10b11a51d666d5804d06f60dc414d8e452336136446e8d0122d6018c941807121c6332238bc6290fda1c5a39ac9871a011c5e6d5865f1c0e010c026837b06d2393438b8cc904f6007408c87f11c5e2e4c70f8425250613244428d0121ba44242ae918e8e2f197c7038e5d0d3a010c0268717068238bc6bc892b2286259c1148d01050204cc4c347179c3e047c2648d0100c6024400c81411a62007c3f886a3900a38ba32fc2551cba1a6402686bb1c8a197c66492271c3e047c6f2465f9cba1aec7228255009a04646f24029801200a411f464f8a4a44b208dc819102e1eec3de855d061a1972014c0290bce0dc41bb85ed0d1a193c08d86cf0d6a0c9c32f8815102e216442d81ef0345197e084858e8cbb35d4884464f903620647bf45af803a007c65444b38e5243746bd8229096610122cbc6b7047d156e1458be289d301344be916b050d0cfe7018de71c6e1aec72e433b8f8e43146474287886e4ab2095c7c7134900a600485e70bda08fc3468029050e1b3c35986b70b3204ac6518ddb1b76359c70b8d0b021238f2095c37106ee0c94095833b06f60dc414d88171b3a383c18884e886770dec1b8829b067e350c189833a867f205c188833f1ac213a61458bcf17921e2c5e9433f86220cee2b58c1882570dec1b8829b06ee0c946ca8d451b86375418d856b02550a1e004823f02371a348e04109902a205c32a885880b336546a28dc312b6376a014c81b10321ad43374009845e002420b8059021200a438b811a84470a1c6f3842f1c35046e08d837706e20c941bd88190bce205c2f686a30b220cec3df87c50f8e1ae414d84e9044636746a68e0f061e34aa111c4270846369c95e8223067d13a66e584271b85046e20b8fe7023645bc7f3811b0a8e46041bb8371064a205c3f587bf1fa6130e40a8cfa867f016c2ad919b1ac1046e351837706e20c9408d841d1a9236646df830f067e1fac6cc837b10320dc440b90090536) (ReplayFast.packedGroup 6 0x25d439490a518d6046c3528217061a1fcc651917b18e615f48c7405780560024014807300da25d439490a518d6019408d8353082e475464d919b00ae31cc0ac8c8f044b15f42074159882e0dec1b48433087231fc6438699244e34e4314411b801201cc352802b005201b44ba8729042e0c3409890dd12ee056464f86750236323c1138c83044a105c219843918fe321c0de8448844b327c186828719461cc46479039103620642ef88150bda089472e866f18fe1544349852d192e25b462986ef07c10896186828719460dec1b886bb0536326c112828b080e2f92143c819102e354a113c81700b6109c8e191092482328a08dc073001200ac01486a500da25d439490a518d6085c186813121ba046c651917b18e6089c641805b0a96157420290ed07ca321a141c41d0cb1089e031857d20f608961bd8371102e0a6c64d828b17ea1e545f64217844e35ec140828b190603c464d413180da25d43948009005200ac03987c702b2327c3e487d31946323c08dc11b061a0c848a98c728237206440b81312012320c85e8c9a80db0024014802b00e61a9440d85f106fa179c2ef8815102e01b463f869902361f1c0ac8c9f0cea1f243e986c51946323c87290ed190e19448f4826082b3206440a8158823701cc365802b001201b463f802900e61a9420b86c30ce619d464b8c9f037a08ac6438439191d01b60048029005601cc352867700da327c3618077191e206440b87c70f92328c08d841d1906049e35e857b0f75046e40c8815102e4a1c64d885b0692402203bc7d3218901b601580730d4a00a40048819102a0bdc8bf822b067500ae014852f00e601dc394897500da10ac093880711ba45ac02692831036205495a802b0182335410b8e54805701cc03b872912ea01b421591450f8e013401481271336201c46e916b250624a4884855d102e046c01587bf0d720d144c681bb19a100ae40d88150056336410bc2731ba5046e40d88170e46046c7324127805201cc03b88dd22d61ca44ba806d085614bc49491090aba01349418807024e25c466a82250505049e03985f10bce177c2f68127050e085c71981bb09610a1e3e38e5d080201cc0148231102e0d1410682250f7e19d43e486bf0fde00ac8a58e2a842f098410b87ef0cea3354141c1bb1ca9085e71181bb1981049e365807280db01dc394897511ba45ac03986a50052206440a821700da0a1c0938699103617c41be85e70bbe0a0c33a833f1c2638e421e90e50d961f34734406d80da0a1e29792b5009a150c1438df70fa6379a2a1c6a50d8514be40c8815024d12ce33b8437241101b62738819102a01b4093833e80db206440a81270d4a12cc15781bd1c26380c20b806c8967112420b8441100e382a224c69906f60da42ef85ed22de48542aa827b0965085e03b872912ea23748b580730d4a00a411582170d321124141852f04c1112602686730cea0cfc7098e55087a4a0c221894919a90a0e141843d0d890a0e40d85f106fa179c2ef8dff1c52439483c8e2a842f00a411580770e5225d403992b5042e23d421e84371bc5085e014822b00ee1ca44ba88dd22d6235c81c804d00e61a9440d8815042e105c2248ddf2506201c0118601197a382c241869304e61c3a10bd2b5042e10dc90486c70a4a1f1c32985ca842f4ad440a88171bbe37dc36187c70f9237ec32881310692217203bc04d00e600a403b8417087a10fc21b842b042e0a0c297c353069e158a141d0a5233613a41308ddf050637ca130c2610c5113a67138dff23aa33e2130c04306f60da4130433f8ce619d472a8e29055e384a115c819102a0bdc3ff917e842f466c19f40778052206440a812700e601dc10b84e9009a01cc03b897d22d64a0c4ba90dd23364294352822b061a06041408df319e232e4048852f22f6352403180f11bbe4424799855d02164234038801f1a4114be6f9881b102e4b1c6fd4217a56a23d2093c2f70ff245fa03bc04d00e61a9401482312336049c10b8e27023e01dc17b82f51cc234dc33a801f06831b147f4920e80ef01348cd86990d4a08ac186881b0be20df42f385df102e0d0473290e51c1e01dc442916b21ba25f488486cb0aba1f1c3df4341809a466c8528d091cba206440a878722f61afc6b0806506823344941916b12fa03043658e61084b1f1c8bf4341809a06ec0488e512112201c0a0897d1a6e45ac00f8070844b1a6440d881505ee083472a8cd5096a1c3a10bc21700e5056617b917e824f01cc35290a5009a466c0ac897512fa45ac9418127042f060414092c4824f437434c8d0919a20d049138127012238dc7078f331dd2018c6b04159809a466c72e8699008601cc01482310012206c2f8881906fa179c2ef8815100e056435c90e51ca2383c5c984a71c6e1c3c4b889e31cc21f9c8bf4159900e01348cd8e5d042e1aec0ac42179cba1afc1578e5082b339740c08281102e34d2039c029046200246498dab02b2085c21285af00e6010c72e869d0d761ae47038e4d12b635642a188dd12ce340429782248a8701348b58929250635e466483411c5d01ce2d78217005208c40048c931b56013440d837b06e2205c6f5802300e60a64680872d02261a742a14073805208c40048c931bd6008c2d78425042e05646d5804d00e6089446e916b2506332404891e6844b013440d8817044a))) (q (ReplayFast.packedGroup 6 0x205440b880307b6216a44cc819102e1ad43dd488f805e40e483b812b0eae082a443c06123ed21c640c881719c5219e01990d8905313c47e24811839a154c2aa803d0d2a12841fd480b84f609dc048905a900f0f0c6ec47ff86e60d9418040bf816e473a059c0bf01651ff60ae806e8fe700448ac47f18ac23f2c4c447eb86623c2a3f3c7f711f10af615e88fc8fb30e1494844978bfe135c24b87ce8fab0f2c41447cf870a09823e6c2d705951cd61de87348f8b0d0c84a4799877e40623c9c0c504e9106631284188eb3104c249473586863dc238bc3db04811bbe6d4895e8d970ee438d80e5134d14b60008d7f1ade14b46c746c790f2208a358c00104ca000a329c37b0ca51abe00082748d5703e46ab46a382ea073234cc71323f919fe1da88128ce3099408a465f8cee00bc7ac4659824a01ba329c00104ed19460a6809b037d193e1c7826703851936000837b06d209da321c0f90401190693c8e66885710ac7454601892e0f522dbc4eb0c8d16be4d8895e8b0f18dc2c8457ba092190a2b1c7531fe1152e73389430a6d150e19c8751070e24ec4d789b506b623ea2a0c77d0ab114be063892689f715dc19444b39fc24b2a254c619018e0732221c3af088512261d281cc88670e5421944558ed60e7c1824449857e0f246b2444387023f5c7f6443f8c26154a21acff7038110ce15f8343060910a615f8343077a0c92213c353041a0c1a212c3af07c510864af8fd10d01106e1e48cd2883313d43234413a15e19021fccf9f1f563ee48738f7a87d304d428543e7877e43aa1f2c48307d10ec61e48f6086fb098c76343419d6e26ca19fcf97085210fc21a8f8e867718dc2fa43218836109c74742f58c4e0ecc8df42b5886e33da157c42d08363a42143c2bf07363f02141d00d0bd109a60718e1c84c30ebc1ea422b8e8e05345f042278dda089604d8c74842f1b84372829e840f198c334870a837b1ad43f486da835714d432c82d9123502c63f1868f104e44e2013c263004e122c13490cf01610566244820682631b848058706825700bc1f341278c7a217a08dc4070b1d03c61c98ff91ffd016e32a805a81cf18f442c404f8992013a060c6a5023e0d0203bc119009a3cea039d195204a01da038c7c90faa1f4c7158dc70096386a036c37b06e2205c14c810680b7201427d4057902a205c1ed865710bd014e38d8c36809f131c68440438086013c70184191c35013e216841b1bfd010e6ef8de30842379a015c0531bc900a61468b9080371cc40a940098a5a30ba000c009005201cc0008c79003636640218d9d0356369c0278dbb0fe6015c4bb90390055015e33b8815102e1fbc0738da080570004039800918f2006c6cc84370052010c6ce81ab1b4e08ac6db84b30a4a25f48b5802a809f06ac6d3822b1b6e10dc060897712ea40e486e84b30cb219342928d1b1a8600fc7df4043886e010c6d3822b1b6e012c6dd80c112ee25f481c916b09661494015404b9032205c3f98126808710dc40d85f106fa179c2ef80431b76439434b8db70cfe1f4c76c4043886e19dc0118819102a1a843e68c5b123a25dc68d903905ea12cc8ca852522ee36da015c0230cb2346c01f82f502e605d40a08d430096071c03881191965006e004800118f200a4039881b06f617c41be83690bce0dc42ef86991cba006c6ce90e50d7636ec14d802b1b420abc913827b0c520bdc1a9834f1b6e1f24209402b8bce1a642ef881b0be20df48728dbb087a047c0158da70456110c1d88db71a36030400f897d22d60ad40388d43008e0892015c11f087a397435d8db30bce1a642ef881b0be20df48728dbb0f9a4894854401b9cba00240008c79005201cc215802b1b4e006c6d084c71b661ae46dd87cd22ce35e200dc001005201cc0048c790056369c21584011cba1a741bd83710086007400f8cb31a3612a40be8db70cea25c44ba90dd255e35e4774855d1b76350c35c83210536006c8984043800200a4039800918f200ac02182311032177c40a85ed009e042c08c8113196633a42549127035249c44f182730aaa36bc8bf86730255013e000802900e6002463c802b1b4e10ac0278e5d0462206440a87f100e215046dd916b1b5e1ae44be84a71b6625c458a90a91b6e278c212402b8d3200ac6d08455242a06f465991911b5d00ae1158db70cea10ac0278e5d0086131c3f7811f1b6625d44be86b921ba45ac6dd864d00e2350c00f8d1b05ea151c896400180e600a4004802b02360d4c0008c8301e231fc02b90ed084e321c1308c8e80af00ac004807300da25d439480011906016c8cd8c9b0a9a0a0402b86b9194645ec63986a5214a31ac10b830d21ba0fe488440f180560024014807300da25d439490a518d60004641805b2336326c098854d0502015c35c8ca322f631cc03190dd12ee40e433b841d238626ac6478141045631bc1418c9e80af206c40b872c800304c4015800900e601b44ba87290d4a206c40c805702b2323c00086bb01e23974337828118fe1a5c11490650a5a327a000c02b0012326c0048029005601b44ba8729233600041458073214a31ac352811b06a6015c0ac8c8f044e25e4473897720721fb43fc8ca3193e19d4398919512da31fc36f86290882325c12a8273190e0ac408e8c66844f0dec1b891d50536156c64d415980560024014807300da) (q (ReplayFast.packedGroup 6 0x7ec24191ef04aa00ac32b885721a6010c196811500a637ca02bc3710bce078c1bb83250002015c0388d451a7e0b546894071800201c403b8abb1a5a0b546bf40778002364c16a8d3c80e30dec1b882991bb633b46e58d950aca0a247ae405780020ddc1b4830106e20c9402b8ddb1b9636546a2856506362fea02bc07100ad01ce3f4887080e32a8c53181851551015e6a18d551ace1f4429c404b9036179c1bb85ed1ffa132c32a8871253d00be0048029800208e2004c05710362054004802b005e00240608029009600dc0158087025e016e0268a7e809700a444d80090182012c015837b0bce0dc440b806100be01740f1829900f201cc02d8d0519ea33741ed826512b627cc3d08ba680b701c402d407386f60dc414c8ce91b4201c608b8c0080b7387c6d08679256500a644d80090182012c015837b0bce0dc4014806100be017403981e3053201e402d828900ee01c413284c91c1501de50180e31699016e03b8d008053226c00480c100b600a203bccf9084633d2039cdab1b3a108c6d04029809600dc015881b06f617c41b885df102e021c0978129097a0a641fd86630e5a00a46d58da10872369a014c02900e62e4444e8265099a3412039c5f10bce177c2f6828925a900a60388e27005233e2025c02b000217c42f385df0bda000c6c18d870ce601dc6bb8073087235fc02591811b26363c35087c91ad61b0c4ba872922f626b469f40738bda17c400085e70bbe360c03b8d771b0e19cc1bd83711ad64acc67291d500e6227414d855a80ef000400184231b0e19cc3f789750992339402e8073009a048c0488f331ad501ce02e80011b0e000c2f885df051a12f4657848b174101c63588e22809b000402688a71b0d01361328263199900be3488708805b007403b402b80020dec1b482751292194a004c89b000200ac6c18e1f1bd6002412a802d192610c408f9101009a36aa016c37b06d2000413a82551b061a140178dab0412232401688871c0d00b626490c71a01002644d802b1bd6387c1f0889b005637ac016805b1c5e206c2ef88150bda1c246f892a700123922015c02d0002206c40a802b0006378c01786850202389c34f813100e24a1c32f8977090640e483b870f0256082c34785251c5230c4039888f083a386a038c0010006040471381310d3e378c342802f06e20ddc2728223086e012c4028c8700c201c493d820b19820b3401880870216048c67c8da121e216942be83d1239901c600080030d0a00bc40d8819102a234483b907d12ee1b0c0388e290d1e1dec387852507c904c600080031bc600bc1bd836904aa09d485388cd20ee239c4bb928709ca10dc643803100c2021c6d0810b05160ac2080cde30002000c40a88170202321c21b813104aa1c34479848305021a0c48a872902b104c621b8001000600bc40a8817022a429c24188c902621ca4140815983023682080c15900020dec2f883690bbe20541ef402b805a00041bd85f106d2177c40a802b018204041ef815982b201b4146c0311e91056602e806c820310bc080842d006204bc0438db300ba1f0c684410182021a7c2178677000205646c7805b1afe14b43e99065133635aa0acc001103220543fc868f0ef61df429282f91e86345a080c69f085e19dc40d837b06e220540ac865f0a56120c4bb897520ee040412a870f0d1e10f47a2829f090e343408b828d025e284a243c02f20ee082c81c812b102a205c447874d187a1c544b5443d8cee00bc83b820b207204ac2f885e70bbe20542f68cd5111e01cc3a9841d09610f7e25c83de885b00046c5815919a1030644d80c0883b201461c40c1800208ea015c0011ade19e401582631972366420e8c7f087a0084060441d9b3200046b78679006210749598f4f19e110760188d990d4a00046b78679102a13941118061100a012c0438dfb0216048c67886e90b4a1ca41e8897522421b0c3e48df7082243c42d891a8805700046b78679005631fc21e802101823662015c37b06d2000420e8275006210b46f98d99098e377c03080870216048c0158cf0885b4b146cc80011ade19e41bd837105020a648ea8ddf09ca43ea20ec42d174900b644d802d1bd61074216c05b044510760008d6f1bde09941bd836904ee2e92016c5df0be212dc44d8001115619f4016869b083a10b424380031c521ac401788d9214e139483b80711b09121e2168487085e30b2216c00106f60da413b8d831c3e09942438bac883b206c40c88b0805b226c45585df0be212dc000837b06d209dc3fc841d005a1a84352842d1b42121c5d082651ad510b621784e50446012c715441d80020dec1b482771136360c70f8265090e2e841f0c42d00b638ba016c67d0bbe17c425b800106f60da413b802d083a10bc21b80030d62321c01790a711922334394898309d21234660916907c233e2274c6b1248e13a41f0c6e91b4100b633e800111b2000c2438001102a1b147ac8977005a40e468b83e105f2149438848d98cfa00bc13290729157000440a8e231b0e39040178685085e22ac3fc88d9255225dc81c90770256082c29282cd0e2123663528dae91573904000881b10321a6c72a88ab11631a7433748ab8002361c342802f102a4aa403989771c6640e483b888f100a04ac10587531871229e1338cae80a7014c5f1489d8002362c1328e509137) (ReplayFast.packedGroup 6 0x10bc15a432d8c260cb20e5c6390395071600881c48c1f0ef43e2404b8072012a224c3470891183630b924c89471a24955406d894601b2300c6fd1225177e1c98f368b7b06c45c7431d86660c7216dc38b05b516964b78cca8a470f146e4427f8d0a09fa1bac3750a45156e34390fc8a970b0c6b842b38d0e0aca173c00105cd14e631b90ad04460682296c55712920dc2295c6010c8913b61d187051d3d13a640a90f489cb0f341bf44cb87421e4a264c6091a8d095e1c58256898f1d543a586608967168426744b1878e35ca1f7c74707dd12361a2909489170c0c244c22b060109760d68909121623f445a825d246d121e44087ce88473f344db8422887b0ccc21cc387120a208221bc387067212cc49d4435a0664912218c5fd195510b66af83d48517061414544239c3a3804789441d8c461912207c5a900ed0fe62fe864487df05347e943e58c4a20d21f0c1dd05e50f7e2bf85c886e3186c24443699b021f3a196c7691ad90c9e31b8fee864302e406580188637083c11b430f89de28c2026ce6d1cd639c408c8ea280530e54026802906ea3f0217cc5ff207d0abe27889da835318f49498ae4805306a402682af005209cc6484029877e00a416b8fe4855f0efc0148fe5055e0b5a16acf13137e231c13442af83520efc12483950052013413983070d1e0abc05e80cf0dfa46b414d8a151a5e287a157c04d035209cc183868f077e092438386e1053506a61248ff481b71c1442c404d849200a41ca83bf009a2c4c1b3837e809b092402680a1841a3f1a029c33f1d1a0abc1908e88809b09241df804d0e0606a414c404d877e00a4376800704920a6c13986e1142a1acc11c4029872a0ddc40a881900020c0c02686530d1e014c3bd87f50051014e1ca837700020c041df837b009a0c0c329868f0012206c40c8815102e1dc42a4854f0536216432b866f01821acc234404d81420e541bb800106020534181874710360dec2f88819102a205c1df82f910ae07d40f786571be2036c3bd854f1ab6014c0268b1717c22ee45068b591762421c4598d1e81b7206c1bb839500020c0c40a82f91be2195c0fa8301029a1d1c2f885df0d2a1de425b80db009a0b5217cc377072a00041818815102e33fc01442b194760a7a050c39506ee00041818815102e07dc050877110b1014e029829881430e540fb81f105620ddc000830310360dec40c88150ef61fd417c8653014209d217cc37700020c040a68303103620546f882f9009a04bc12042f98e8e205416aca4717c22a2a158c37700020c0c40a88170ede216206dc0db1c8e48e2146c013001a0352145c59f1a810a267e781d284e318341f5860f0b7a17ac2a9426d8c12029c6a342658e0a232a111c25124ad082e3bb8a231c4108261349049105107e631080768397147c0c98592838b005c00a91d883431ecc3d6866e831f189c61f41898c4a17e443c868083030e1421a87ce82b322d47e88f36826322d47e88d071fd62082095c60502ae152a091c26d04e20dfa08bc6b50e8219ba057c08b021a02bc91d41158cd20d1c15f866310e50126024922a8203019420740c18dc21aec33740778bf21912039cd0707de0a4a038c0e308ee13b40d0406d8dc6024c240405b882219a4240405980c2063a02bc5fd0c4a1b1a029c0392395013e4db85608097050494c40478666398a021c8190bbe20542f6877d0e221a542a940278fc61c4489b85528013009c0048001046d00be40d88150d0e1c1a015c6870e11009e0178009004e011c1bd8369000200ac13a881b0be220641b885df102a205c1bb85ed009e0c9c3c387e9129622640cd80530cae015c869885b00da1a2c8f7804b03ea037c02180590f422b7a02ccb73161a2d8c82a8b6e80af014c32b80270012011c027837706e20c9c3f48899032a252c35a805f06f600ac14d818906f617c404c8369000209d440d8819003219bc01b86870086016a029c0270012011c027837706e20c9c3f484c2809f017c2f385ed00e6013c0299121233a163c0d181a503d600440434053809e205440b805322b607bc42d405380be021c0fb885a809f206c40c804e804f009c023c8010211009e004837106ee009c1928072804f17b42f3859303960dec1b48001001200ac13a881b0be2177c40a8817004e01740948087006600dc0238657172a216425f86d50e11011e2f685df0aa6179c2f8903100020ddc1b4830106e20ca440a84b90086014c02c80471d4235aa023c047061e0c4c6dd405397ee2c8c5cd8c0b181a071460940479aaa344c38e8d48804f0dc42f381e30bda164c004802b0be2177c023903122a20004013404786f60dc414c83690002002401582750066011c0438135004f0cb40e5800900a61a2c343802680a7072c2f8837b06d2000413a80091036177c40a8709097a117c013c0430bce17c41bd83710532177c40b85ed00da014c6ea83f9210633440138e50808f01e400a80330396206c2f888190bbe205440b85ed008e05d4025c04b009f1b3c934404b9c961544345845f0e12216432b84bc808f0024000881906d2205440b8377060647bc3fa92170ef6434c0b581fb0cae010c0298dd507f2013c707402b80020dec1b485e706e2205c1bb85ed006204bc0438013002a011c030805f00ba0c9414c81e3009616440398057038e476c0b7922103f2)))) (q (q (ReplayFast.packedGroup 6 0x4a840ba80b9039a177404c47578aba2e443e381bb00ea18f40ff83cb105225744db863903c62e8400880cb0e6309241d081b110e2400c13a81cd0246176c39887ab227d1cc62cc8ba50b2510661248b8e80eb20a44af8fd112ba26dc312875716b60ebc9058419166220d4353830d070e208c218867b0dbe1cc403a4ba58b762e625d0c63d03fe077451d851f0c4a18e434a8ba1174e2e642dd8ba50b252e9e2cc8ba58f0e20cc1da8ab29743147c31c8b9324162e643c38ba49733475480c4b938b322e642c8475b8c7203ec5c98a3a837718f40ff8b91037618f4284875b0326066459180cb174601323adc63903c60dac1b683cb020e1d6c5d04ba58b76072a5d1c0cb00660dc25d0c61b102a06c433c87010df625645ca86790df61c0408387450cde1b3c5cd8b8f16452e6e20586be8eb70e843fb875b0ece1f8c41385952362072c375866f08162c8c065820f04f92c8e0ba801901720dc23fcca150cf106ee0eb81dd164643bc0dd8b9b0cf106ee0dd800d04df46ac0ba41bb8df6186c40a863903620dc405c87f9037609bc08185f509d2017428e82cb069a08da5cdc3a10fee1f8c413859503960194081911f01723f641b84b2383ba186c40a8639074206c41248aad171e0dc451d851f0bea01b447d86790fc6072a3abc6cb1645106620c87568e8b14743a24b998b361e1c2124b95802e2e4e28f8574972318f44304b8f874232d2023c381008d2dce58485a915e92dbe16284e89647310c5ee8bbd17ae2c8c5ea4b638d962a725b0c2a915411d5e1548a8e8833310c5b0841915d21d5c55b4b5b98862d6c5b0c2a9152d2d6e20c8b4d8e5a2a5220cc41912be0aa47e88681153d2cc65e1897b18052c8e340903308311d5e199875708712c7e0308594963310242354af18ea21d5c5784b1797fa24d45de4b158f0e373c14e4b0d8ffe3cb41834abb841a3fd4116882714d1003600a800d02e92ab60d8824910e2050c2744aa989361422531cebd021e3bea29ac1b116e22c4c12584e883173b0475c85351d4d002e005818a8a07146c2814a31840a38246dc4a23879a09240d884e90746205469182d717ce272c38089230561285638086fb0cdd284e6c087d894234044165448792be25a472984868fa3346481b87d094070e2c0e149f38cce3b7a4f1c6ed18f516be2d78828930717f4323903312ad240645a8fc8917f22fc4c44247848e2402441c6271106063a40cc81921391bde37b89831201247e48f928493633f3430443199c3a0c6409048318e3220c435684da935f2efc1ce82bf068e3eec0cb81c516e228ec7044935a05624d42b046c392be1b0a4d6c2250e551b2e27886ca932717f44c986469357396c4af49a5857e14fa4bbc34312ed266e3898798932b0ec406f8b30932725747e6826889170e6c10682bf0915263e3808922931b245c47c4981925e40cc207497d86a200a24bdc4eb12f31c6c8fe43178776203c0d78fcd136e0c5c47e4977872a0afc29f89748c9f0afc1a28c808c13182c45989a90c9e3ffa132c24904c9140e0b18df4899318241dd84c90a063e8a456c75100a23fec5f089b30276055443f818b0526446c4564975918226ec2a28e250f0e05ec39a44158d7a10524b9c1a111c525c6459895d13520a4c658864692db1edc39a496b8ee237024b3c7710865105620a904100ca08124acc7a70f3a19ba4a5c34300510b1e1638922929338ec6dc4943870a061431682889273147451648df927a145c31d820511be164a49bc3a1018a0732494c6392542078a48ed04b06e1033605d80cd0031246e34486870cf124561f584fd146a12e2489c5fb137e241c2db4905840a223c03280971476040a46dc6150a2e236a47dc7f70cf1237628b861511ba1ddc710816b124e25242ac48f580da19e2479c3710c36368c33c48e38c6e145c1e792a1127a078c89988df8b3216cc8ea48dd8c36145c3bb816b11b716cc2aa48d9875214aa468c51f032605848b248cd8c46137207ac0f511c5232625481fe886b17f421a893a917317e477348b19e26133470e48ab833a0caa31accef0db50fbe7e888b51a0e0fbc4a645b18c6a16c22b2c5650a892276305889c912b066c3db913282571d4c09547c385ae10ba112c3eb0f861d1c44a8a350dda089485f48a781363b5a44ec3af070e06041f7842c811f0214047489b870e4b2a44cc78f0766061421d488f8c723c52443c395220d21ce07280e316c121c60e3912b02e9216e51d81e28ff3282c24047ef8c2a411c2ac452d8ed219e443b852c8d971cb42e886ca8fa71ca412bd03704ad1f4630384188f8b0f148c547c38c222f844a6814d1366335c7b64793866e0cd4552477d955a0ccc567474d8072423c0b84741877a3ec419583730f0e373c14d472d877213c438d88128e5317ec20c471d87b600a2387c3cd20311ba607c829c8d1f1a3c371866e8d8f17f42d5862309de3ac449d46c58f4624f2361c5fd10511ac62fe8eb10d011a9645c8f748b63145c2d885928d431d7434fc615208e35b234dc61710591a5607e80fb003236e487c4685847e1a0e01a82388223209c088467d858a455233cc3a5240119ce008800d034919860da80b506cd197e3a38e148caf0f148754655867214aa18ec3810639194e1e48f5a8a470d1c29141238002048a145c3b3051510be0d98cb6856b) (q (ReplayFast.packedGroup 6 0x2e4e5668b8f85522a6a373c6e721e52a8e3d687b3142a47844328c6c8efb2a8c3be4b618b3244fc63684808efb1df45594b4d855241642d48bea95471df45514b17833a065400c4aa3957e0ce45514a378c7a218a4c2c1a10b31016602c89da922f0c841b84247875e25746318968811b0a44046824691f713ac4e948f58bb642e23f6c49503fd1e4e3f689d48efb1e4c3be486586e6219242dc2bf065d1fe63818cbe8883110400c47ed8b5227723b3cc6d0b011a462fe85f9146d14ee108866f0dfa232a29bc7b90a6b1ec4337428f8362172c29d847d208d07765058161177e0e840d8806503ba443c4e540598c7a016443041d998f6164202cc1d900b218f442f827d8ed623e20eecbbf1416034430c83a1036201945b8910f08fa086413e87030dfa19bc20380090a1612e414784bc83b318f4430863d03fe016446881dd0172032c00c81d9038e072442f8d030ed6497438086fb142a09cc4ac840b060e20142ca45058e9e14da215d10f00ca16521f0c5a917e10db61ff92710d161a444c241dd8c7a0774430436b8fee201418242b58fc61fb418242198002336a0eec05903b218f40ff885f1a06234431c861b06e21dac92e81670e021bec50a81bb12b20864402880106d607740838b9b05690dae0f1836b0f35086630d925d0df61c044ac8d03142a0dc40b3876b102a234431c81b106da46c420586b716e2443c40483e10131076631e88610c7a07fc24a81d700b223441d082190c7a07fc0ec85bb092a075c0cc90a10a090ad629a837084df3a5c15a842b1f15076631e805903fe07640eb826e843307342ee8757043209d41b991df0ffd1d5e0cc92a1221e0262137c8d10332125442f826f10c1125605c875684df186c92e86fb0e0225646818a150ed620540d8837102ce2dc4887809905e6496c35b8808824f17f42fd8ae880b306e431e81ff039e01643b38127205a282c0688b61079609bc0a184948fcf2b0c1998ab08ecf049c50580d100b218f40ff86390ace016c0b187e70a92166c2da81bb09e217344af8fd116c22ffc614916d18551d6e3408af48d47176c28f86a28d5f3ecc019846e8b031b34369866e892b09241d081b10d5d06ee1e5885a824f06ec09343a7874206c40c9819903b2075c9509141221e02e467341bb972218f40ff81bb0c36205431c81b111f61bec5ca81bb0b3616ec27985cd12be24b447d86ed0742186c1d380590b0205d40e6809b092a312a2c0c63d0a120e8430d83a703fe032c5d181cd009a07745568074874f18f41d381ba89230b2c63643a78b6a21820ddc63d03fe0e9c43083a10c36073405c80cb254218e41968b1716460db403281bb0922078a1b6c59521fe1f8c3d387f8837702e406592a10c36205431c81b1081601940f1836b06da06ec3f188f50b0106ee8d881bb142a19e437587670cdd0e9e31e8861074e18f40ff83a10eb62c5c48b83cb15592c5e30d88150c7206c400b851f039617d43f184810df619e248bc63d03fe18e41d383a10eb601d40f1836d10e11d6e899875b205d0e9e0e383a68cd7186c40a83a1036213a413e82cb0df614742ba43a78c7a07fc0c98199074e2c8c5d181d70a1201321d3c63d03fe075c0ec81990326066c30d88150c720e840d885170ace17d488784e921ae0b2c94d858f0cd619e42a88aa9074d1abe357837e84df092450583a110e101d600690ef04dd016631e805900ea217a42ec49b00991f9e0d8863d03fe18e430c85170e5a03442b38a0b02c6152403a9133111e1af4394885c8e5b4a8c30047298a2e1d744ac869f87e649fa2a4c19903ae4a84220d10f1e4101d650580d103fe016c03a844110c1104631c8410888323e438286390fce1f8c208c1cb0b263ecc63d4075941607fc02d88f90e0a03440c98fd90459016e47c88151416186431c81b10a2e159c2a485f508fa11ec95090472176102c44740598c7a07fc34f80590bf617f448b8ae880b301d42b386150c7a07fc31c83a10362016c0cd8193033207640eb92a1221e02e404c85f121ae0dfc165929b0cd618f428b87290b1e1544208805908820132394c5b321b21416282804c8d3f064c0cd81b100ea159c0cc910f03b20e840eb92a1017202642f8837f059619ac94d863921ae185428b88610b6a14242c78551074f0164026405b8c7a07fc31c805b03c60f2c1d380750a2e189434f85b50b261e1c39488328d3f245c03a863d03fe18e402d81e307960e9c312869f09e22c5c323895f1fa21cb45ed893b17b91a7e28b869f0b261e1c9058729937e241c3948b4c922f01d428b863d03fe18e41d08b910b6a40bc2c9875b8e021bec4ac469f8c4a166c322896911021cb454e8fdf151d016e31e81ff03ba01d428b86250c72245c02d869f111e16645c9859b0f0e2c5c322909912be2f747e8893b0b6a2f6a34fc6150a2e0e840d880650206025c2fa80010012447c2d9927280b7159c30a85170c720e840d8824901fa03ec51d90472126052c1bb82c50eb61994334805b0b6a1a7c3f1859280b706c430a851706ee17d482387bd0e7a166446d805a922f18f40ff80750c2a145c31c81b1102a17d404b84810df6245c33c407580ea2d6e2fc85fb15c1234e0cc8193221e2cc23abc0cb254106ee28e90970b2501d60dd8b910f8e18f40ff855d00ea09243ab819b11a61064598c1930742) (ReplayFast.packedGroup 6 0x404417540cb803619041ed83d703ce18f408285ad0196159c43289d881971eac0828a0b02ea00fc01980cb0a161b64120417582ea219480045ad8c82006c42681070c02079c08283db07ae282c30c80d103620e5c31e879d0b6a159c0b185ad063a1d9c2f290e90e062414026850b094e370420487f508dd1e7631e8105001a290c00d884d020e18043ce8a20948716ec850850b00991e763d3879d12b21fe4108822c9443003482581050c7a46c42ca8a210a16112c51cc44d047d288625c84bd009a01042238fa693cb247c530474390321fe2320c01b13ca0efc320884d072e0f6c51087ab14661d0c1f34a33833a2762510c4f10f321c4c5108b050776049c4094a21970a2dd433f4a1da09a31b24f6c62514e91d0e124911104ea09ec34987070dc2462a2f6c5ed0e860dfa33fc67f1579279600d8641109a279454d49e780320c8404c49e589e2247c0938882923f1b2c5c249178a3a1d0c636866e920b005402f80610b2a23d64ac913f18d903fe043805f163d032e06580ff009919060f3801a8b4f18942ff85a70c81234e1c988d291c703b403a48d393764a544df48698ed621a422a489588d200dc238488f93ca27b2437c30510d338ec86047018c6e1bec3808ca1034242b2432c19d032a0c72408d15b21811fb6106808323f11f7633787c9820e1802357c8390d5d1e0e3bc869e8ecf145c2c78067230d174e2e9840e8ebb305c628873189263132394cb3f0d962c72369c61723c11abe30081a08d07248c29c4341918a16a41a045f79b8208ac6fc45dd8bee18e40d985bb167a2cdc28b8dc10e5a16b408d875c8b5b16d43d387288a630fd406784ba89cb302462b8e67169513066038c551cce2d22086c7b7021912ae34686da892300ec88b4411882228e2220c9e71cce2872208c9ef1442415452143f1836a367a1d3c4ab0be9006e00d91b8863b110405e801885e714c44ea42e9902e0924272423d81a21c1425d41dd875a3f7a00dc01b13b505f63e48a3282cf3ddc1b6846a80b731b40d0405984f608b401f910e8037016431e805b00360c9c2da87a30c6e145c2c780670362205c30a85f50ace0e84422816702c6411c887832108fa49cc13d416787421fb40e640758c4e464a00dc05b00b2211431e81ff00ea016402d87a30c6e0e8449e801b021a12540cc91290b1e176c0e681d70c7a142c18e410d847a165200dc05900b61e8c03a81cb127a0f3c31b8817074206c431e81dd092a066c357816702fa282c0e684f10bba075c3ab801b24e20fc4222810d10120ba43c1929b219a16b2174cd03018221a2086c6bb074206c408684190b5a1244393410d8d76340c060891e80371e8c49e84170f8e0ba440187f508a61a0c3978153074e13040868ec11d863ae400d8ea685d3020c239417d80b2016c3d1893d0c6e01d41e7863d03ba059c35d86af0332072c40b83a103621044179817d1f6601048e8880905d24a12179c7a303960f3c40b86d908e600cc887817505e60dfc1778808882318f402c805b00ea077435784950f46072c2a481d7006601320b3c19b092a072c1d081b10b1e496c2ed81cd03ae1d5c0b384108d5f066c24a87a3039624f41e78637102e0e840d885090c32282c2a48bbf0822160c35d872d0bea1c9c24d88ae882343fc35782cb0ecd07763d181cb127a0f3c31b83a111ea164c2ca82050a3a1aec2048321039a077428484110d0601040dd836c8d0711cc3698581018219ae126827a88230c841d080330d46443c0dd820d10dd07761d088f5039a164c28e859503ba1fe420840758c7a07fc31e805b0b760164285880500ea20040eb866b0d0636b2335c4950099130674c8e8b1d36006c73a43a79d0a043475a41539d9e3bfc77781531de50c76433804c80eb016c2dd80590f4618f403a81ff047b24f48ea820480eb016c02c8075019618f40ff85bb100236b4402823e80eb18dc3d185990a3e176c2dd83a10c7a07340ff83cf10020814402831d214208f43988074847b0e840d88167221e086411e431d92ca20fc006405b8c7a07fc02c8a37079e19ac02d81b1102e18dc30d85170bea23742b383a10c7a142427887dd0b3622543be8357074e02e424a81c711c624a4482888f0aa62044787878721de111c8e882811d0a3e0c5668abd1556130418e43a7912a0f3c02d81b1102e18dc30d85170bea23742b383a106e23ad40b18865120a24a477783a7049604342c784e91d0a061c6d684470aa11f7602c8a370cd6016c278863d0a12205c31b851711ba159c2e6896110f6234c05c81c70b7a238c4798ca70f0e1d1c3be87dd1601234e02d81b1102e18dc30d85170bea23742b383a106e221946ab877d06ae3ad47c08eef0b6604346d68e8490cb0f3c31b81d7012e1b9c46f8481194e448c636466b8c7a07fc02c83cf146e2194556861b0c6e205c0d888d3049209945ca866a91a7234c5a6918291a701641e78a3710ca2ab430d8637102e06c44698b9517260924335c917040a355c5988495001e0dc401f866a922f03f45518916955b1bec921867895470f3c1d08aac91a70344505826511f201d492f9243040a355c39388d30efa0d5c49e8ba30afe31da432c63d10ca07fa4c7cca10535219602c8a371726234431b8865019612540dd4865874206c41e782491396205c217861b06e22a8c432898f1279))) (q (q (ReplayFast.packedGroup 6 0x32c1cb8b350efe07ec4148017049618e44af8963125a228409080e501ba08cc13b8111005e1fb42a7d0d70bda163a06ec54f08d23e141ee80dd17d1125604d84950642072418c904d102e18dc18fcc6d1729054e31e85ad035601f4038858909e2105c223845302a63bec7bc8f91063e3ea20a9c0cb0b5a06ac229844700e218f423c84f1082e006c1eb8641072e08e4000820d04d60dfc0a98a4303ce467c07183c185d63bba0a9c58d238a051c7c382cb25361cbc0a980e517e101c62d681ab010601f427884170c82006c065855d0c7a298c03885f103ce467c0718eef1dee0f04186865d1dd50f0653181e7233e038c1e085d113163baa2f8c3d7072e1dfc0fd824b013218e47fa85f121ae496a1e0c17b03ce467c82580e306e2310c8eb40718b5a06ac22984470196006c2788a63082e190431e8071148617440f3919f01c63bcc7778eeb1e823bf2038c5ad0356114c20384010196006c2788a63010619041cb863d02f616347c38071166a1dfc414824b0132257413d84751262481c466880701ca0f02038c1e7233e01c457341ab89e216b4026921f03560ffe2358471007a1b5c1ff41ab809a18f420481ab0b13355c0fd8321038e065433e41ab8812101c065863d08f2006c02684f1082e0f5c3208397047e08dc36b920d00020834107826b122e0dfc2c48a4303ce0c840e3919f0272424c07187811de63b3c7778eff1ce2008c0d545898196006c31e8589209a079c06a83e190922dcc36583c187c20f022d6c01b0c7a13c42d687fd11ea00c405ec0bd01a21dfa4d3c5950b2218dc42c8f6711f11ff600d863d009a03444d345ad89e219042ae85ad0ffa276447a8f69051a207c0ce81c71f023e6c7bc8f29195a3c424ecc7fd0c8216b427880cb13b2017c2ca881f23463bec7d584d91f3527663fe8f6909e223d640f8a6290bb08b413d820d04220dcc887891702951ff6278881f243d16b6065859700c241bc2d645978b2e12aa392c55b0dc21c1c4248724895708fc25582368d1b08fc11b868d21a51f46887880a8a772f0429d8b6685eb17344af8fd105ea14ec5b28b7912762dea18cd19f16e6038c18c40d58c3a035488a928a8923409c24882768b73245c2cc4011802e004487789288b4f0dfc2f6913f0b25153e2348471006e48ca1e0cc510d962faa07fcaef16062aac82a8a568197032c07f85b9003603fc2dd88051002032c2a7863d0a16169c1e085dd010e08fa1e0c3c10c72078c86c89a68b4f006c42680ff0b6a16ec40280cb10a6153c2cd84f10b9a257c7e888b50fee033c81189a30dda2cf43e88c35167a1f4462784e5180a169c5a147d19ffe208c1c68b208bbb017411f43558c72078c0cc80871252024c02640ff819618f40fd801b06aa29842a783db01be032c42980ff0bba0efc12483970db208fc03580831476072c84987a70ff2409c04d82af024222844b188288a9f032c00d8853109a153a1d3c87323ae27921bdc275045a0dec42e83a68a9f2b945828a570fa22c0a1aac01b06aa03fc065863d14c2279c4ec863d0036153c041807d072e0d544f386d90472083410887fd020a43bc31c83c1221e23d42f6859294c3006c07f863d0196153c041807d14c21b641aa82390002083410887fd03f60e5c31c83c103c6064c47a910f253a20222a7c6d90a9d29866ab81fa82f323047e688b51fa225740bc49e783ae07ea320c3db00350bd65af82f5178d03fe00d80cb072e18f407f897d077e0f9c124847903f618e40eb8b990c811f761df8249072e409c15b82170e0d03fe3ee879d01fd1746769810f1d5503fe3ee85d100360e5c4f387f50fd21b3c1198a61019e03fa530c22d04ea1fe41b9874493cf1f7400d80cb0c7a279c521c1fb07ae35a24f3c35500be16b23eec5d10036032c31e89e7109a153c3f486d50d9e1f7428e81fb03ae451a510c1b520d1279e2e8801b019618f428589a7809a033c05e877f83f60f5c49445d18036214c06583970ba21b543bf8233134e4584256c4ad0459269e2e8877f08be08cc36786d50fea006c31e885301960d54004839708f207ec1eb86391aae078c0cc8867010e155c18380310c3a245c11685f50dc61c1a4d1c20d14d23fd2499d06f0b2924160fd81d722651dfe31e801b0196214c1aa850d0ba21fd436a86cf0efe1fa40fd81d71ea2165240fc63d25011dfe0048397009a11e40fd83d70c72355c0f18237041a083c83f877f122e03542ab80931715174600d863d019607ec2e8854f0f3b01744d146418b2249242f645d1878218e41aa81e30332153c2d6c0870af7083c11c454f86aa08fa065c01b10a6032a29dc6270af6063a205c24d003211fc4f342eb90e62af48b98eea8197006c426863d019625f46818351020e19040f380d114162efc300810502c22c4c18e8c6912b219bc205850b05d60132205c40b0b021afa175c40b00be165440086be85c7160423842b784f61a4c13a40cb8362006c42683970c82079c068861914160f5c1ed814d0196092481382750dda1bf438182030002048c4ac82b7028621c428b85b505d628cc1b1881923160cac06f905f0a761c4c0bd85f50d66187c40487470a9e12e427382e323ae07442e88e7e85c716b42e885fd170e2da44d384e106b224cc47682e28b5b191c4af88ed1fa2207c5c38b6910260d6417142eb8f32) (ReplayFast.packedGroup 6 0x12e01b80330aa5009e038800d0a2e006c1eb864101960e5c31e8859102e18dc06a84f1004e16cc23c90d9010e290c009801500c218542cc85f50f5a120437187cd18d9009e42c863701ca14241cb80d50a2e021c0cf804b0b26290c0e3802680970e5c1eb88590c6e03540728087082e11e428b88170422163c8d182b323b6012c049820d227a000c13f826a8567145c2c7841708f214941eb839704aa009c0fd877f0222024c10683070a7a000c3c2826b9de63e2c26c8f94804f145c30a88db06423f54013421188a6111c11c820d042209ac025837f0e7a155a0cfc4790c6e03941cb80d50a2e067c5218615039a058c9398058833f18dc0728087072e0acc2f8861503ce07340b1819e85670e5c203858d100e1c94335872681cb017c0308f1481ab00c4107822d22c612b2038c00d0c82032c31e807101ca035442c88f90e0a408c432832b0f721f2485d40e580e218f400d80cb0c82003428b83d7072e02f402680ad0a1616cc6e083eb1bea061c63680e502eb42ec20386d108dd0396056804d10b218dc1bd823f041a112c251858e80e31904065863d00e205d4284804d02a603942c442738c26285441686eb217505d6286804d02a60cac3dc84aa82a706742c44071801a006c32080cb0c7a01c418d83d7072e1424026911502a620544248613020e05d48ed8237002e092c106827306fe4a6c41641758c2616cc28b85550aa6209c0ba84710da242ec7cc824d24b61baa0bad20d047d054e2d98859102e18dc11f82370dae0834135837f0e7a038478a9187241a448c2ab40e18a2e012c8a08557241a163a038c00d00360f5c32080cb072e18f4279850d0b2e013423c831b00e2290c30a81e7038e02e40a9884911e62a6c3b9891f01c20fec7388ef71de6107c56d41538012145c42c86370bea4a7c03684810f5a199463683fb05ae1502038c4790a1a0134004851700e22164309815303f6071c05c88dd11e61dcc3b083fb0aa646842408e5918d9054e31c83550be901c631b823f19de12aa006c6410196006c1cb863d00e20bd40068d57056602f40fd817514160fa4019844d10ca054c42c42b3801a0bd400d8641019618f418f80d510b2041c38290230c02219419587b10f7219bc36b82ba82eb1c1481188f91aae0f5c05e81fb14162aec556822d24be05d4108853481ab18dc65387b701aa219419540d5841e408c50f9206801b0bd403880cb003618f400680d508c6113403e8083017a17c418e81e71416147c0b0904b134d035600680710c7a0fa2006c071063e19040068461047d003631e801b05ea02f40388641019639bc1f080bd08f20f5c1cb88590c6e0354521800d041a268c41f82b306f614743bd400d941618dc1cb800d046e083c108823f0d461abc838858e81ab0ca40fd819301aa003c2a4432983ce282c8ad8fbd22590c7e038863d0a150c661b9824d0a6a0ca2088c63902210bd631e850900e104460c9910f0a9d035618d892880e3006c32080cb0c7a01c408880d485d7216447c86170e0a244425b86490bd617942cb85990f621ee433791b70577084438b428d841a2c32088c3970b9602f4026845d00fa020c25d8451063a1c1400b811110b21dfc4328152822303741eb804d08ba01f404184bb063a156c38280170a3e004442c877f0c6e1abc505904b0b3103762278451047d035603880cb0c7a172c08880d50b12067403e80e481ab01c431e801b01aa0374521414390e6048206ec59b09e217344ae8fcd03ce2a6c0c78a6e81ab044404d80710196190400d81090c7a11e42cd83d7072e15e42b9857d01ba07ec1468193028600c480b80d5221e024c424837f0bea20ac16b82ba828718f400d80cb0c8201c423c811101ba07ec0c9857d0ae615e404d81090b360f5c1cb8143109208dc135837f041a0aee27885cd12be22d40838b3503564a6c0e48a030e521d4c77f8fa109b23eda0e4cb35156249845fc89351775062e8ff871682870c6c06a40dd8afa15e4084863d0b96166c1eb839703ce07248d080dd00fa067c826831e81bb02e420b839701ba01b4240824d05762ab206ec17b0aba08fc11b86c1041a13c43888c430b9a0bd44b0887b01ba2aac3a98fa11efa1f8432e411180e2032c320801b021218f42e5847907ae0e5c026845100fa020c0888d5703f6050c0a9885915762c8c30d8aad058a13ec5ca41538c6e1edc2cc87350d45050e1cb857f032a183c0c68b23081609ec15b8706822318f400d81111486079c5ad8a6f09e2220c54d411180e2032c31e85cb00360134041845d0b3619041cb857f02a607ec3bf90c10326092c3ab827b056e3fd423f81110e0e13c442485cd12ba26dc0d5875d0286062a0d5c5cd12be22d45b184c082a705ec026807d072e079c825819f06e23f54621871109e20bd40c580dd0287043c7778eff0f963c0206ec6230a761ac45834071803618f403880dd017b033c05e40e5881201a206ec0710b5a006c1eb8641019618f4026807d01060c7400b80110efe282c0a0814301ba0abc53140dda33e13c40718eef05d60ca43c387b70f422dca038c4f100e23bec00d80dd03ce21ca038c1530c7a16b40d5807d00e2162404d847900d613c400d83d701960e5c06e81e70642125418c851f0b0d03760a9863d0b5a06ac03e80710b12026c23c808300d613c400d83d70c82)) (q (ReplayFast.packedGroup 6 0x6c05687988163311c62c8b810bf60822056c0e1001a006c1ed8029012e010c065863d016202b484f8a1081c3006c1cb800d012e09241df83db005217b402180cb0c7a18e40f380e1208a03ec05883770206039442c410384920e5c24840e590561bec2ba40e18036079c31c8397001a025c12483bf07b600a42f68043019618f405686e701620ddc2fa8859202220ac07040b1877e092427488588087006c006863d0c6e02c40218ca70f6e1c841df8249072e0f6c23c80c1103207ec3fc88ca808702c400d8817001a0efc12480cb072e18f41ed847900520ba42f680e503f622bc30c8a0b01a21bf404881871442448c4388aa9100e3704021868c81cb006c1cb863d08f2003412483bf07b600a42f680b107ce075c0728807202a1aba072c637107216642c980dd173102c600d8637001a0efc12483970c7a025c17480b1194e1edc40c82c512460adc06ac3db018207ec45583208183066c19540b180360e5c006809705d2212431b8817077e092431e83db005217b405881fb0182427c165913f0cce19b440387070b7a409a060d0450b7a1f72058c01b072e003404b8249077e0f6c01485ed05d213c431e85091092032c0f380c101aa03ec0eb80b10b66187404884810cda1b8c070c2cb210a409a058c397012e09241df80290bda18dc058859281ab09240f38397077e00a42f682e90c6e41143ee81e32166064c048929b0c3a16cc0708f851601030600d800d077e18f431b80cb015a2e640eb929f016320e43cc40ad80360f9c0064097800e02b4049c6ed027d024640b833a80e317ec2fc8c4080cb0ecc03a405d8a2e10fa02dc4070d6a1652025c637194d00be77781131d09003e2d98174801b00340078104802b17344518120801f00340eb801b0c7a11e4007805d07ae19040658397002a00bc877910f0fa2012c40c805990b22854018c7b9065500be107803104ea0dcc1924015801a075c31c863d08f2003c02e801b07ae19041cb879d010643bc081910f0fa2024413a8ff50bda048c89f859301ba1662007c63d0036032c320800d002a00bc0828517072e18e40f381d7001e16cc6e089050b221ce435e90ef1eee01943fc87d0805f041428b83970c72079c0eb802f0b661644482806521de3ddc3e8910f222e3fd40b780b10aae111411f402f83ae18e4007c597001e4a7a00ac00d00361904065863d002a00ba013c51d0f7900560828027002a0e5c0cd90ef1eee012c42c81070e0a18043e885dd19860cac36b81168097066c3db832a804f00542e58027009607ea013c19b021a216438290230a160baa00ac105004e0c6c4c3847907ae0e5c31c81e721de05c400a80dd00b2216447c828d2536497c7cc84e90b32443c48b86d70bb9016631c83d7072e08fc11b86d10dae083435785b8802b016442c88f9051a3d9c215801480b318e411f82370da21b5c10689170d5e164a013c5cb004d00be31e8059001a006c32080cb005e041423c83d7072e18e40f3819b0a123ddc88b80710212024c36886d70632206413d889700b5024e7bb90ef07ae0e5c2ee818b0206443c2b88407012e202c40c85f5142a1872038cf7721de14240b3836d00ca101c239910f0dae202c40c80c100b728546538858805f0034082801b0c82016418d800d130e18f423c83d701960e5c31c81e7166a445c28484f121de05c4017859b01ba17340c5895f12c21b0436886d7116a21ec02d88491576245c0d5859903921e1c3ed87df05b21d4c8978a5280b72164256820d122e166489f805a805f43bc18d83d7072e059c1b68065080e11cc11b910f10ba00bc10685a680b3032c31e85cb001a190400d8397004e41d418d804b03f6445c31c810d10b22aec2cb85950b221ec43dc85db142a20b483691188097079c08240278b2e261c2ca800f847e1ad4255400d803618f40068071001e009c2d9807d01060c7400b85030efd009e0078071001a190400d80cb0c7a00243088517072e11e405e850b004e17d4396847d0086290c3bf8867041e14c486883f50ab21c143ff90130471010e30880270086002428b8a0b10ce151c147823d0976018442c87031309010e28b804b01ca021a013c63701b631c2007c00f1aae01c4006851700360f5c1cb863d004e16cc03e808308f207ec2c48615039a411c0b180590496102c953881904ea1c1c33782331092101c3dc8d34804f003c6ab807100d6003400d83d70c82032c1cb863d09e6009c021859b0b9a258c450832b064a1edc3d887b906e6216450a827b0136050a021c1fb0ace021c072832b064a179431b87b10f720dcc42c810704e5009e6ab815310ce265c0fd401580864a72007c071001a190400d863d004e024c2d984f30a1a003c31c857901a9003e2d984790c26205428b83d7072e17d400790d9010e290c009801500c223745b0400f801e00dc019857b0902156433487fa8127006c01388490c7a032c320800d00e213c428480930c72044403e80d50c7213c4309817b0b16412c946845f1f0e311c2fd83a68223145c309804b010e017c06ac8730781024e28b86130096212407280870126164c78a86bd088e3e642a8409388f2184c28b88150bea039402583d7072e03540498929143a120206ac5170c26012c0438479102a0f5c1cb8abb01aa111c2f88111123903563098517251a15440a0882700b1) (ReplayFast.packedGroup 6 0x10a205ac213048102ce53780b30c7a07fc0598377109217ec16c86270c8e257c7e8800d043902ce1bb83fb0352006c05a81030816104c05988450bf6189c323896911022b340b3cb01150e059c55e40b38c360e940d883cd0c6e205c3db804b0fae1c7c1278b9510b60674059803e882706a41fd8103108a17ec313864712d2220456683ad16023f7c555440b8bf6189c323821b92be22d41bd41038bf6189c20540b586ee0fec00d863d0436211405a810303f9086e00d837707f618f44318a190e3e086c0fe43fb8352189c1fd88490bf6102e323895f1fa208721fdc8490c4e006c0d481f108261c742fd86270c8e257c45a839707f62b0452d8aaf0766280c2058074882717ec0d4864712be22d44ae8931072e006c025894b0e260fec52d8aaf08ee1384501840b81be026c3ee43fb9cb6295a1f0ca890bd229621bbc37716090f5e1988f0b14f50f061238abc86ef0ddc4ae842300350e9e581910515990dee54385e914ad0dde31385fb0352191a1b6cd1512b906361b1829d04a206343dc872286ab0f14883421b8742031480183550e0d040e1d2861b079a06c412480c52006086c37d8103090203cc14c43558742092406282b682d30924265416382d2058c07980f700310cee07b829c86530a7407980f723090c961a680851e990c8626a821909950c7e1a3915684370e8c1e68249063e178400386ed1f8e20b414d821b0ec6248a18fc3cd04921c047e3821b131d02d61e282490096218c39083a30cae03dc33082e910320b1405a431996d649845bc424d833a065471f801880870e4c2fd89708037010c54a801b001a010c4e982a71501062e1c889808037010c54a818b0086006c12685fd18922124625424d8086006c12681eb14d509361db81a911c5062e021801b152a062c2ff87f114d6079c528418b87721c6c0d48812821b1c6c2778812808706a40c5824d063e04340548a9f0bf6010a086c31f049a04340c5801b0632286a18fc24d021a003453b424d8036062c086824d054e0c760068a8686372a242d48a82849b09344ef83198506260c31389c503ce270a126c00d138d0436086801b03d629ba086c10d1535087e3bc816d043d08765438957160502d605a8a1504f608b4126910f043a19ba17dcb2b0bd22e7a17ac16502da00620c5c1a903150b5e9318a2c83574874546418b85ea0b5c17d801b05ae00342fd81e7035618940c58646835706ac5f9418b92be22d44ae89b7031615840d5430f9542262453a42f585ae0bd417dc2fb12ba188c05742fb936e3f3454d89890ac229d217ac1eb00350bae4a78add0b522b5a16cc4f513b50b5e424801a859713c451e42bb8766250a159c611122902be2fd85b6803b007405742b189e20c3a147c4f111f5086617d821883f316740fc428d877a221a144c00d15ed09fe1e2848c822b0f1408a406380c61b2204bc10b012d09761c7825c82b30e4c0ac4275870a10b2139c3ad051109ae1e582b0847b0ea455e42218fb22912107c5fd070e14aa0a1c5ff070a14aa00dc1a915ca2a6c0a1801b0bf603b48cb401b803629ba0e4c24b049a12020c3c20d16a1050e548801b158e299c086c5fb02130edc47140439306255c37a85d50a65006e572801b0212010c53b810d153d010e00d8acd0212010c15282a903ca271a00dcacd0212006c021c0430286061c0e441438086157410785fb14922a8454f81ad0c4611dc40791fd15aa16dc38a871912ba257c47f88b51fa21ccc7e19105195604f43788529028508461cd80d4841f0eac2fd862312f616dc5858a5d12be25a41c388b51fa222047e18fa3220a32ac1ea814d01361bb43a382d913322ac2021c043033e072653b8a4905062a7a0cfc2a5150d010e2fd86230b6e25744af8969126222040218a9b157a011c52b8aab07360eac1c283d5160605d619880d482130424566819f003607940ba8a9515d60a943658a08835727841538a8c833f04245668175152a294457585ff12f1062e53b85e91491061e2fd897b054a2a320bac109159a2a6c2fd897b160904260848ae482cf0e0c94841098bf6188c2db895d1262010c4b48881021221140a9cacd157a2c043ec8a568287238448140438c72329c6ab8713008504260f281088037079400d413f88261582021c0df0085045e312875882232a242498a7a821b188c4c14109801a20f40068acd0a023a1a01fcb7106e100ee110803f00760dc202cccef00b1041611c9091047d040e2f6809081cb16cc8c340e183361edc46f4093800e024c1b340db9042289a058c0b113b903567e88f63120102b620386cd0159032e4ae8fcd131102f602f929e8163498451240ad8f4e1afa02cc91b0db5003600689da804f009c2ca40438c463b2a018c63710721662006c0310036003431e80cb0086036c81380cf0492232c1cb82770c9a0efc1ed80bd03f600a407e81d70c7228ec510909310b223e434b87811bf22e64043929f037a08fa018c63d0036032c0068043015a025c1248397077e206402c81fb07b6216428484f1102a186c1f380d5104e285401887990dce1acc8d08f850161035600d863d04920e5c1df881900b207ec42c84e9058a186c1ed8029204e19e413b829b01aa1a5c3c083230a6e145c951861f01c2331458240e194ea29ac489874080b30f6c0f38d570336016408140ad801a))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c1d5871b012d0f9630885de812f025c1f2458787a22e422bdc79311ba3ce21f1c78b07c515e65c789da828f0f141a687a50f5e45f419587c51fc6248c07980f7028e1b5400c807f047d097e62e83d881e3182c406860901e2097c6a345758b820fac85f847b097637c415945718dda317a040c4bb21360fcc933407b810201ec00c412387461ddc71083030dda001c091455b81e649f2209c34d082515661cf87771c4218343748531a4de480c4914505810a13f409b414186860afc1cc87771c4210cc71d926f02823774282829c8a23185c13f83450a2214c490945538cea43ea2a4c5492359153e3bb8dc08a93185c3bb816d07ea3d922a0c0f906c645f43748251203514f692e88608a630f343ba85308a7718ec37c86ff0a222bb449188271db914d63cf827e8a6714cc37c86ff0d0606843b189388a67185c90988c30da61dd4390853882a31dcc34f400b82a2002a298d0950a5320e411189188a231be437f89188a1b1bfc369403b874a186c831803a8a0b03cc00c42b784920f341d18657024a03dc32c82b71032248c38744fb86724632279c1a1127113ae288859f025513a63a8838d0d4913565228185149513263ca8abe89230e4c1c88a46891314442824485833e2b3221bca4b0f2a2952206c3c5069a1e7c85b4227a192226a050c227014104c61c9813087ab38ec0a2422b8fe229220bac20d1fea268c11587fe820304042064167a186420204bcde102ea26ea049caff012e215404b8093108e21445668b05075e2a1c5728b0102ce295c15285d705562a6c19c833713b62aac55e81ed0c9e29ba0b3cacd160a2a1c0b382a51535059e5668b0103d229bc0b38fcd136e389470e8f130a8a05ec06f87130f0e1e341518abc82cf2c044848167074f420413ac64f155509b61998a4a8127024c04b8acd15360aa44ed84cb108e054e3f88b048127054c04b809315ca2b344ed826d10a22c02136c3a3108e2c141d78249102a09d41368a5703d229bc85a8abd0f1a37a213ac339066e2aac1aa8abc82a7025c42881ed03e6211c582815314dd07be3c68a1282a72c0485a8abd2186054a036c06d026d040608080aa830f09241e28b6e827729345648157154902ae35d829c81532e3c4e4409795fe2b9404b813b030e2c0a053c0ab0152029c5234187950e0a0c0fa8a568157270c05589c682772b940fb8b0303ea276c52b8d1911663f3409d813d83de29ba09dc9db109e2c14783899d1535025e5818aff012e2b92039c13b00e503fe198889a812f03fc5668097030e04f426541838ea20ce413a413d812e12441d681af1096181c1c3880d03e62c0452b843715560afc1ea890912163f3445a8fd10382070c1d3892f090a2bbc1f78af70c5a23fc0e981d5027a060c03943d587360e1c1ea83310f360834244418781fe2b3404b84cb012e1244303818689232a1c14183a983e6295a0c3c1f314ae212c5808153086e242c0c38aaa812f025c572427783620e841744097902e276c1558a8704ee2af41e4884b1602025c5378b8f036607a44908a5715563abc645409785562a1c303843715560afc04b8fe5171d09de40b827714de0ea45c7443983d2295a1d4c3a905562a1c0f48a57014e09b463a83330dda1f0c555427784ee212c58042778752181c1c383372522466421c890915de1d1c3a88fcd155622a457b8fd304da05ac52b40ff960a03fc5728acd15fe132455e81f313b60aac54383a104ee07a4537427796062b341558a87070e181c63282a9074e2a6c376824904ee08342488954899307cc4ed82ab150e07a453782a9216a2a6a07fcb0501fe2b945668b0315fe295c1d78283150e13244ed8c8b055222cc54d89b721621c4c7ed44c98992132e0f68a6e89932c0c52b8283150e42d43f88a9a898305ec2d840ff95ca2c1407f8acd13b62c0c52b8abd075e0aa415580a704da2a6c5438c750666092437680a1155503fe07f81ed15fd03fe5728a6f01fe12b2251c4a3161512b653784951609128e63e8ac0892b2af463e8af681ff03fc55e8b03160a181c5668a57070e0a0c26487f118ca2a1c04d8a9b11e20e9a07fcb05157a2c0c57f8acd14ae2aac07f8333113912467e68909008e2aaa191c32313f1123e0d882e9058a0f1a246c5fd2209120671087770dca0c0c091905088770ecc3c7843a88ff3b9410c4473868e2692231c34519e5117e8c4892688170e8c20543dd879e0a620e4c50f0bea072413d86ed104e0f742474453879e092407c829888170afc636840a88a3006c57b43dd87ba156220cc2bf068a366a084c4eb0211102e15f83c9068a1e6c93187b521290f1e20c8a3b0cad092e15f83c7036613a4125839b18da102a183c353060d111e43d8b2e887f0afc1a28c991b723ec2216c4190d2a195a122c6ed048910ae58a917c882701e411b4307841a268c328830688170d1c3b58c691c761e7c6dc8f7087f718241c38c65062e096c7ff431f8f560f140d8839d068e045415f8d03063e28cc6e2866f032a148c6c88ded00320c0c1278218863b08f41ea401b80362b9210dcffb13523f3471288ad1c3902ce37785cc815f2a044e9921914a1006e10d801b015e0aac4ed40af803600340598623015e257c45a837b03ce2b3210dc31d0037006c05983cb01f2079410d437783d62b3210dd0eb0c46086c05741038336) (q (ReplayFast.packedGroup 6 0x3f345d789da819b004454d80ad057a063c06642d9878629b2066c0cd03e229bc52b85ff04b6168c55f8c7d1611096e1db8152819b15740d186210c7a29bc06e8fcd12ba07e41e18f3504a6295c12d8527019a16b212dc5fb05b2191a129c55d1da2133a0c7c641057a02b42ae8a9b00222124129812714de0edc0c7852503e2096c0c28ed115f1063e0f8818e84a70af40568a9b002207c453783b7031e149412d88a9030a3f344ae82530ba2173c2fe863f08762c1a12dcabf1582292c2d185fd04b5063e2ae82f1031e2cf457c895f09aa06147e886071581194627889de8597049c12992450595190615e80ad1536004442486408ba3094c27386210aba49143228b070ba22962320ca6f01ba3f344ae85ad855e094e3108e790c8e17f4583418f83f218842ae82f10c8a17f457940dd9152063c4e64013902a38843bb86ed0df210cc21491350026094c003828c819b249c066816b124e38843bb83db0df212bc25a886b0aae172406e865084fb0e4413e4597956631f45694587873a232215ec107015a2a6c008863d057a07f222fca6711522aca15ec63d08be29bc1db8aef0bf2167415e4527956e31f457544738bf216740a943c3957231f457a415395f2061455e4107890a2a6a056c0ad15ed039e91685e8815b02b421880e71536054c00d81f1020e03241b380ed078617f431b801b076e4ba42cd85270a2e184439684728a4f189c1db81d514ae05e457744738a2e18dc3c181a10b5a201a083c3c30036213442481070c22145c07685fd076e189c0ea92e91182166c0988a56878721245814107876e2cf4581810706360af2083c0ed076e189c0ea8fcd0c12295a073c0ad15360044239863d03f60f0c0738d89020e149c3f889e08a4f0abc44144738c7a07ec46e88530786149c2fc84728a4f149c2bd820916e5149e1db82bc894337e41778dc08787003400d863d03f611e431b83c3102e0edc31383950b0e145c6d8892702d611ec50284a121b637e44e590430ef20ac42cd81a10cde173440386bb12ba149c0184587909221342c385fd076e03b4974807509e21e4a2c3c3b70c4e03b40ea8fcd12ba313c2078b06831727fc4f889fb0c46062a218c01114dd09f65c0898116ed04262fd810884b70e4c31392e915f2191481b802482f30e4c0bc41078bfa17e43f88c5681ab17fc2fc8b0e815b2bdc00d80111536096c5668a6f015a041c24289891f9a2424581889b06620e6c4c480d51181041e13e8484815b004454d825b159a29bc0568107018e10c424245018bfa1402218cb03131223047e68fd1121210c444d87470662268a280c5f9189d041e0068500815b36241ce8d0315361dac422869b0dfe1be43378107015a11cc2fc80ed22b911ce3f88c50815b02b440f433d8b0e2d0214ac5ff0bf22cea12dc0111536190466f8a6f090a2bdc062892704b60cf44c488c11fa22c0c577829516010cf60628927076e30948c182bd81da4ba212dc01b018a165a0bfc4f113f9027e239897480e70eb41c38627035e17f4406859d03f2083c57c895d12be06140bf8fd1067a10c424688f70e92096c15e4051875a0e1c31385fd07f2015c2128f8912be091c3798fd10f2e1d24218402580a201cc0e0400b871e48dc04f81c1004a002a330c52f03fd1946368807d08d919363dc860e8c8309e4008ca9b00222aaa30fc4031f35105620a907b1279025e4af81f88023025c1bb80108c2b08548e445ed85263ffc04d89e286832c0c5808a5715de13c41a040118bda185442483db0022079c1ca82af05122c0c31085fd0c8e257c06ac0d514ad18762cd8dbd0e5500460f380110c46212409382af054f191c122c95f116a0dea008c1e7109a21241ed89db0c3a124415782a70c82004457b86230b46186a008c5fd0c76205c0d9863d1b62145c23d80110f6606843bc87831b82166c28585cd048a0202008c3cf0022187a153c61d0c8219341538a468c9b0d041538a828c830a9c5444081902e36c43d681a108fa02043bc8db501a5187e49e863b079e205c0d98db111be11f423d819900321c9c1098cef047118761538a8a86f70dec572461b94ae48d45434615812e2b321f1c5a307c517b62f68097159a079c52b41178bf2045a2f6c5ed012e0dda2afc47711d6157c26d4607957e231455c46018a262aca2f6c5ff0bda27841dc85f18e360abc40945ed8d962c122f0ca8b1a322a022efc59d15e9175e57b862123c648d44ef45d18b3626b22dec67b0ded025e04b8aaa8b6f0fd41f989728b5b1c9c35d858e8b4f3cd40b2814924ed025e04b8a9a8b13257c20e45798bfe1072205c4ef2445025e2bc8097081616222c3c5a314a9102e2c383cf0366169c2d685b70816067a2dcc5e9150916de00d85b90b6e188457b45b980363b322dbc3ab23f6050a2d3c5ad0b4e067a0dbc617036d16b63e383d1146d161e3e3858682eb17dc58540978af205d404b45a78192165e3828ca482eb05d42c5c845160106de3bb8e210a2e06dc81e417587a218f40cf886303ca2c0c52b83531f7a04bc1a98174860f13f4112424ba252496a0c8c1911e69025e2bc8097160a067c0f28a57160217fc13e824b0ed6006c55e8af70a2626ec45a8306812f025c58240f581ea04dc66781e28a371dc428d816506d649da04bc579012e16260f28a56812f067c5818625070a) (ReplayFast.packedGroup 6 0x267c0b281771db60694044868d140d08a61a78395057e3c8c1b1829d049e3d4c4a441b7803e157417882cd002605ec1a781e7005218840db804990922cf40248644836f007c2ae82f10c420abc2e6895d128a08a40db89d513ba414c4f042298aba0bc42e6895d128a26dc310822904b7144c52e4229964a2cac8298b26836f157417885cd12ba2514310921d15062a348298a8882370f2c0d98dc524c60c12044c6d1047d020645a92530a7e2a2a02dc34f047d015614992371419007e12d81eb08a22bdc144825b059a004c31e81e7003e015402d80890c22145c31c81b310b2024423d834f03ae237c79a87b30f5a020451d868f0615040e28b81b30c22024423d85b680b7007c12d8395059a004c31e805b020621643088517079635a40d9809108fa24a40b680dd07ea40f41ef87790eca03be491893c80b7096c00f81e70512016a044c1e700b719ec157805a80ab007c12d81e705120b34009863d09ce03bc07d80fd0a1602242d98df901ba0152077c01f04b60e540f382cd002618f4077850b0207145c1e58d690326066431c81b30b6612846e080dd0f0637143b2866f1c1a046a077c28909ce022633d805b8b9a01264af8fd1004f0d044ef8b0113aa1244497402188fa24a200fc1b30c720b34009825b0512007c01080fb01fa0224081884903ce19ec15785cd12ba24c402481d707b6016c077906f0b2a1ad401340ef81fa041202dc1d70c4618e4166801301be185c40a80ef00b6009c200920d09c62334389847504460fc425c92631b6a28ea077c1d7059a004c07e80fb01be18e433a823f0802020c466801908ea0fc2024c1b30c720b34009825b003e008407d80fd011218f402485ca8113205417a81b680ab059400c40498b360b34009825b0512007c01080fd01f6205430b81e7039e0a0420b82af0b9a2574498862300920f6c02a844f08b6119c06f8237062a27a410984b9003211d409c84dd09c21aa4202892b228608a478d8f2480ab105c07e80fb01be18e40e78281047e1174041801902720fc423a84dd09c21aa478d8f2b1e4a3c9c33b90fa8093096c00f81d7004306cc31c82cd00260f2c6b48199109218f41ed80210092015417582b11df604148ce8f9b09b23f747d54055902a145c6d887771c42127c93f40499ad2185c40a8639036646842e5847d036e05b4494402187b60b3400983cb1ad2079c2a7802100aa0124044808304660a6486087fe81130f2c23583ed0045015631c83db079635a430b8849102a06cc2c184070bea11f423d89290e46498c1098a6911250126166801307962254011d275125100861e58d690c2e20540d9857d234215fc2b9847d08f624a41f6808308da1b5c36882d70cdd007e31e850b0cd2096c1ed8651059a004c1e58d69033221241ca81e709060a2420b854f0cf60154838845708ca0bb43688021003e03ba010c8270df229a4391829e803f188c27385cd12be22d44ae8931136e194416680130796096c30b8849072a079c31c848305120f440d9828124264784335822308f64a8c6e284d1097e143c177809b0c8249640448049003e00840118f08811332346448ee28093134402488851112437447392af0cfa0ab202ac28904b60e540f38849059a004c334854f09ce19ec20b86510796120c1e881cf05020bb438b8459089a020c4948089049e3c8404d84af00aa03be7828ef50ce23b8202ac66b0c4617344af88b512ba24c44db82890c82496402a84d101de227c8af88e9124a0ab4202867da46e20c44f7466b9f1a3e943388f5485db185c40a83cb0366084c494824f1e420dfc25782ed2425194612d81e705121942334c25b10920a24334810307b619aa33dc793063648740d5466b859a004c07d91e70c720b3400980fd0c7a142c3358a390ceb18e42c8851f0d0a28ea335c05b20e2009e01385908cd3079c328c59b13b61906311861a8c7f03e41e586e90c6b0a64808900f0d763b6a307c0f9079643aa2e8c24907362ea212dc63d04b6218a2d6ca690531096e12d8af68947185c90987750ec6248c3744037806e12e2033c06708290c3e8608309060a08c41178470857b1bfc25386351d25096e16680130c7a006c299886083c3093c79041ab93ea296206ec5171c31033651f81ab168902b61e588d1177e28ec704892880e3157417885cf0bf601c444c8ab68027004454d80ad057a004c42680cd10a603740f8839514de2c0c582809f14ad037631081f105f2037453784a304b6295c2cd85a103c20c1c29380431f9a094e4548abc83c32b7c63e8ab481bb0b642ce825b14dd033642683510c42214c53780cd077a0afc0f088b312ba07e4577896706f2053417c86470ca2341c52b40cd94de188406e84a31f9a17f44ae80cb855e191a009c2bd015a2a6c00880cd0196004a091c2f90ba1004e31e885906860afc1ca855d04a61ddc71083030d26183c09180130e16081c33687ba82470d0c15f83bd0245094e2ae83bd0686094c0f88a6f05e20c3c4ae83d983f2133c529430f86860afc1de8fcd07b20c3a129c2bf14de07844ae81f904a62bbc52b84190b5907867e683d9175e27820c7c87303c1032e15e80ad0c42157454d80111092063c53782f90196181e7688644831f07c40c744d5843a2b9221dca730a7e29120c7c5ad031e29ba1e1c6450b9a17f4328418f92ba))) (q (q (ReplayFast.packedGroup 6 0xc57b8229079635a405682010c7206cc36c802315ee0abc31e82cd0026000c11486d9079602b41008853167a0d441ca8d0317b220240be8083125249f4389867f160908a61668013079635a40cc80030c7a02b410083510b761fdc4008087043f0b3400980ad000618f41008351047d084e1a887f50209021e0438035806a331a0efcd7d12b1008e2c6858503be020c01141df8e2e11bc2388001094a48c20bec3cb03661c5c0448001026741744fb411ba23a132458440f59f5e3ca42b58f9a81b30dcc30a8eda81472efc8d7401f855e173400f895e80b318640bb8ccf039a05247f9405584fe3dac14e4053868a4942024c6d10dae19ba01ec635053900b6093802983520a9a00fc029003e295a014c8b524b201544f5401f92be22d44ae89b70bfe3e741498b9d0a262ee2001c02d0c7a130c00f855d059a004c1e5800303ce218c4308a230c76079401480fb01fa10fc20a8b71007e14248b480d7007a01243bb8e210fde155c10385190b921f04236925512790126147863d0b8a0bc41ff8e9500b20cfc1fb402983ca288c1ce83cb036608140458dc506fe028c1278679087e1c2c2d2891b042a0dc40bb823a800700b431e84c3003e157416680130006218c4308643073e0f2c0d98205011610bc6e2837f0146009c1a280291e7e0c240d28ccf1c86281c11d92551c4100a61a280a3042a1c2c14e9213098a1c8449185db05ad009e1cf848110dd000e016863d003e15741668013069e00a40f580d9051e01240eb85090852014c42482cb0e1a257c45a8fd1004e3cd451d821300063afc52385e1138d014e31e8509051e21643df80530eee3cd41858a3a80a7036431e85c505e23e0475e8faf1e52029c1898ab6809300b41668013069e07ac1478029003e1574024884900a5027649185190559012631e885903d60f2c1a78029072a18f428480491c42085c103870b0e4618541b988928093036431e85c505e20122045c37307b9014e12282ca8093298c75e80a713a500b631e8049059a004c01680f900a6075c79a8201177e28ea029c2cd002618f40248861003e157401680fd082a03ec07c80df013a218c288863b0c2e0e7c26183cb0366171417881d704022efc8c28b710376285c8d6809b02960a5c290893d0f8233bc0299213061212bc4bf822f08e23a4c18a82b11ef23eb47d491eb1f55014e2ae82f105ee087c11d402d859a004c31e804910c6218430b80a324261bfc0168531053900b631e804910c60b3400988610796007c2ae8511040a493c0518067013a1714178802d03ca014c0e3817703bd014e30b9213073e0dc418484af12fe08c411784711d260a7415884c51f5e3eb490f817d1f5100b600f855d05e218f42e2804910c6185c166801310c206cc1e5839f0a2208149278dc50146484c37f867300ce05ec04e8621050208048608309046208bc37484c50e42248c39782d70592143c1ec895d12d22514440856f0ada00b4273830f07fa3a4c6078c2116661f64619402d85e218f42e2802d026625fc7bc8fad00a6154c7d4402d8d5a042c178863d0b8a0814339863b0906073c07a8505005a0af4781808b1d8900b6356810b05e218f42e282050ce618ec24181cf01ea141425382bd0452022c776802d1ce5022e04589b909a2046c74142299d523aec5cb8ec88237007401681ad0bfe3694771409d859a004c31e804910c6218431d839f003e15741e5809d040a037c07c80fb01fa08045b88bbf230a476450b809b0eee046c1788cef047e087e03589db055e005204ec1d7059a004c31e804910c621841cf83cb249e028c182809d0ab22b6204ec01f0aba0b34009863d0092218c43085110796493c1cf80a3060a05dc33985c505e202740f281c703bf39bc4ed40a38eea1d8c491829c813b0e7c10090c1192a128a024c09d01460e5431e82cd00260f2c1a780491e6a28ec0b682130616087c1808777036e2162024c09d059a004c1a781e7005203e400f86210aba0bc4024801f0aba0bc431e85c5013a0b3400981df069e079c01481b30986028c21480f901be0e5431083cb10b21efc15786170b9a2574498822906fe0dd423a84e10e260a6a114c61701fa03e406f81b306e609440df8a3b227608a49098305028a17d423a849b09ba3de47948faf0806256a114c6171e1a1dd4931822902960bfc69342298bd631ec25e83fd08b202220dfc2131c621ffa0dbc3730586248c14d4139947e144c51240a383ae02760f58395003e157416680130796073c31e834f0052079c0db820503c6494442c87bf0bc6027479a87771c4218341858a2d0c3a1be433782990d3a093c14e801901a61acc11f807d0b920fa41588a631ef23bec4a38ebc813b0b3400983cb036e0d3c0f38029072a493c16680130796078c2f3801f040a06cc6e2837f049e157417882cd0026494415785cd12be22d431e85c510b20a0414e87130e461acc35d8685047e034c1148827060a05340b88139014617fc0e0809d06b20e3c4098a0e8147157417885cd12ba26dc12d8b2b12a62c9a04ec5ff037e043c04e80a31df23d5c77642298bca31c481484590a1506de1a782cd0026079c0148395003e15741e581b30c7a08a4339896f249e06dc0698dc50c2a0a7c424870921d217ac14e82ad9e7a48bc491429f8c2a0f2c0d988590f7e20543bb837f060a) (ReplayFast.packedGroup 6 0x7c3b882cd00260e541a88039006a000c00f8395059a004c1a880390c7a00dc004884d0066008201cc2c10a35008601b83cb1476493c01b8771079606cc30a8dc5060a0c0c3848219049e034c00c90e9140e179439181bb199e0692004c771079606cc31c85b512d6169c0048a3b004236c201bc77107ea25440b68db50b82142c9524035872a0f2c0d982bf032e10cc1818e3b08fd00ce00f8003108a38843b882cd002600cc4938035040e48148278353061621ac128826a806b05ac1cf877107962efc2968105249e0daa019c63d0006214c1004027824e0a9a011c0351519007e1668013003e183c1668013003e03e405182cd0026094400f80f90046000c1e5863d06a600cc53482150e1600dc1b981b324ba19e42ec802703c500ce0f5876b0066217a01bc62303ca00b201acaeb13062c2a00fc00306a60b3400983cb0072007c124820d1fea34bc7b486d90471007e01c80230c4618f4147800306a60b3400983cb009a34bc01b8035003e213405180fb23b2080200fc00306a600e4011828f0c46013401b8035059a004c1e58d2f0c7a142404080fb22d2476405780a71982007c1004081859a004c1e5804d053100de0118003059a004c3a3876b024e191c4ae895f136e3f4401b835306c609fc34a87e50d09013601c80230c4618f4147800306a60b34009837306ca093c0268035060a020c0408965109a2dc41004083820a276c543921d14ad0206166801304a2008c0018353051e006c311804d14d20854385803904660d941b98305049e0f2c31e829d0e46045435c81771012078c2cd85c30bb2173403e925d12be2dc4040404d859a004c128802300061d1c3b58523024e191c4ae895f136e3f4401bc0330046006c57b812700ce064c91e81e7006d00e6011800306a60b3400983cb036604cc0268249041a268c21381d70e9a02e401c80fd238d0136166801303660f2c001802300360a3c31e850902660d4c0d2804d03ae4a248f980830db242ac4008af703be3e4474a8f9b1d7a107c08c89d08107000c1a981a50046006c02681d7251218f4284824124e2020c2368ada803f008c147801b000606cc0f38853051a2bdc0578087014e007a0ebc2cd0026028e1e58298809b0b3400981b30796000c011863d0a1204cc1a98251015a29a410a804d1476028c11f404d859a004c001835303660f2c0118133015a0132099c353034a1dbc3b5875f0cde206c09987f504810696367823e8327006c57b8621024e191c4af8fd1247a277c1558ad0809b092412780d7009a276a099c75f05fa04ca0bec5fd10f2437a0b8c23f047204d4097808523e9052607c83cb1ad206640c98929028b02fc0f040b580fe02d2077c29d05321acc76d40ad86e60d9471d405b8c8a189458240378bae296a019c76f0ebe1f8c077402380060b3400980230066106c2a0403380b60b34009802301f200dc1028003108a183c0f283cb042e1c24015803280b70b3400980371186008c07c820503ca000c31e835300b61fa43fa86cf0daa028c33782c31a0628b433981a5028a0a84182405b86a603e41028033046a24f4491875f1a060b2440481a50542016a019c353193a223401990c0815726dc2898ab8810713bc137403780060d4c1668013004618f40f5885f0c2e00dc31f83cb0a7a1bfc07c924f0df2000c3b5839f03ca115471d81710106170c051880924de1ba2051c7e90d9e0b24337408389fa1b6404282d30a0900de1668013079618f401181eb10be20540d9839f0c2e14f437f80f9249e0dfc12786f9000607946818d6912b224a476d819310d2030c19888051006020c055925b006e04dc253881f1d26293c562849715bd00de0618135006d020e03d8407145d008e00182cd002618f40118083109a112410081d7177e28c2041c08303ce26bc3b5885e81070d1c15f81b3079608041ca8dc50a4610cc71d90c10851019e53d8513151901663008ad2803b39ec76a801d1d59008e00182cd002618f4011884d040201645df839d102e0f2c07d80fd16e2028c50b82b5052e24f202cc2cd002618f40018023109a08040568af7177e0e74157805b00b236b428581df243e276a02cc0ad040a019c1ce81b3102e186431d86d90106333c0bb805902920734914846881070d4c7a6405b86a6022c10285c306d605dc7a6402380060b3400983cb0c7a008c2ae805b0b86020c0f38619177e217c3b5925d020a382492781df06a6476422a8a07038e276c0be8e6e83bf16742d08ad682fb04e49378808827308cc2d6405b80060b34009863d0106079c5df885f0ed6016c082c0fb01fa0d4c8ec405b8c7a079c42f8003177e0b340098e0906a6016a041c0230c42000c16680130c7a08044be8853010e0f0c4ae89b70105020604089c30a7e277a040c08114ad021e2ce8aee810704e4310861a80b71dac8ec807d1e99008e00182cd002618f457b80ad04020d4401180fd03ae016c04187e90209020e07e8351020a2004499405b81fa03ec31e80ad04020d441ca83cb0366021c3f187e900b6020c50b8dc503bd021e2dd81cb14761b64041823e8047000c31e82cd00262bdc056820106a20f2c6b481990452008c0be87e3010e18f4166801300062bdc11483cb1ad2066401180ad040205f43f4821e82fb0d44681821310121b3c36a8edb0531008e31e82cd0026)) (q (ReplayFast.packedGroup 6 0x4c1df83950986000c04280890012088c931866f12721e1c6fe802e8013021404484fd2022413c3918edb08f6192425e83ed024a02dc00492bf235900b6002863d0b9613f442c801f0c2e21841ed81f1059a004c1df83950986000c0428089005a088c8f092630cde1bb41618745000e15dc39f87b10f0e01b406f802f805e00dc3d08af4806f035418c8b7c805f17e401787a125d200d61d98ac2805f27b403b895d136e2e0491f8b6c805b021404484fd2022413c3918edb08f6192451481db07da049405b8241001205748d6401f8cc619942864015805a2572002c0150c7a000c0fd816b124e0b3400981ff077e11e426183db003e21640178ed1059a004c00a863d000607fc23c81fb124e05ac2618395077e0f6c00f8859005e02ec5df81b90a4a0a0401b80350a160ac42e481011f363de4788854d11ae26440024037803213e479a83b1034500d603e823f01121b5c0db89f70eca2c6a017c6110a2e18dc04890db08f61de43b281a11246201a00fc92701762efc0b58e210eee23746cd86f9096a155c8ec82c3249e172402485dc802b007c16680130c7a11e400181ff07b60e5442481fb177e007400a919f0f2613c4071850100ca2af200ec3cd057e0ec43eb827f08c6093c36e8ef0802b000c01a8af70c7a007c0ff8849003a037c01b802f002900de348803921aa469a017c11f0b9a25747e682530099007631e800303f60b340098e09006a068c57b85c5177e007c0ff83db10920e541e6829d05323cf41b9801d005e01f4030850b056203d2017c01916e247640a5873b171100761668013003e0a7438f883b006a3cf400181a315ee18f42e281fb037207fc1ed8849072a11e4241868d047e105c024802f038e39bc86a801c805f0b34009801f079a0a641b9829d0e26188430c8003039a0c143a390cb08ea12740178b4f0d2219144e3895d12be3f347e888a9247a289a01ac01f0c7a000c0fd8bbf03fe0f6c23c82cd0026017c0294015802a1a4401c803525d1005600a82af0c4e17344ae8fcd006d00560bf8069002a099c5aa40698c4602045ac8b5716a61d3c0be405f8106022c33188cf0955014e029801f0c7a000c0fd8bbf0c3207fc1ed8849072a11e416680131c1218dc1668013079a000c31e829d05321c7c41c837300d201ac02f807d00c202f202fc00300bd01a641c87130c6e1a3411f86d70092147427990cb0b26163c3a3847502f6112c0178b4f0c4e01a2029c01f0c7a000c0ff83db08f20b3400985cb00a6022e04186d71081020e1ca83cd102e06dc6e2837f0342025440340538c7a000c0fd82cd002638242e58bbf0c32007c0ff83db10920e541e6829d053220e41b9805300d601f402fcb7123b200640e6874722aa026c0bd80830c461a4402f80388107020c27880e30029020e3118a5f010309f45c14053859a004c00f829d0e3e1c4c31e85cb082e18dc2ae8619000608fc36b846108b6113c0249103096e147427984750b321d1c0bd802f0c4e014c034c69100bf191457c895f06b20ecc7e880da80a713c431385cd12ba3f340e881d302260ecc748865d1d0100be0bf80390b9a00bc311895d1262138455e81131d360c44740404d800629ba01cc18b140100de0ea803587662af200fc0030c7a07fc31e84c3006e007c00182cd002607ec23c8bbf00aa427c01a4037803e000c57b8b7f05e20b6408d88b9005b3f344db89db006e00e200fc01f01be000c16680130c7a130c42c802d03622efc84f8035009a467c2bd8b731c3a08244638abd0bf226fc398404d859a004c001801f0c7a00b40d884c3177e427c01a80df055e17344ae8fcd13b600e470e8a6d14e247b4532403994ea2554561403790660ed455e4035877e0e541a191b31dca0d52010c5f915dd007e1668013000618f400f81fb177e382458b8052803f0b34009829d059a004c0168e09177e18f442c83bf072a1c4c01a834f0532094471a801f0d36476403e806100be008200fc06b059a004c31e885900061dd43b18c85003e0abc02f85cd007e258c04d88a113b604840718a6d157a29c408b8a74806b000c8cf857b05aa2dca016c0030cb500862e5926f0b29007e14c80ef06e63b6c11c86bb05fe16548aa85cb0032002603e80ef047d000e0018009059a004c00f860f12fa06cc1248771079618f401080fb01fa00b417382010ace471a016c0fd01f608042b391d880430d4c4be863d0402082c0108d96804f01e403440238bfe17ec52840098046000c00481e508a2188401681a9108a009a016c023059a004c0018009003e0794228862101f21dc41e5802d1c42085c103870b209e1a4c3ea835314d100ce477895e8047000c1a982cd0026000c00f8009004603e43b883cb0c7a00cc01b8035040a022c4b783cb0ee203e401980390032146c1b280a280730a845038615124620e478b4035806a07ac42f403781f20afc0c88197028a006201ac3cb0ee203e401981b3102a0e7c71088450072493c1bf824f003201e450381a5209d00ce0568298804716d406e8148801300cc004801b051e2bdc310802700120a3c019800303ce2b341a9801f124e38b400d8af70c42049c0018771059a004c1e58d9723e636d48ec808b24fa1a640114009800618f41668013003e00cc0048353177e079c3b881c51b2e28ec010c08b10bd002631e82010006) (ReplayFast.packedGroup 6 0x189c52b83bf15de05e44698e1d1e2613341b68646803f0e5404f4007859a004c0018005003e006c0038845007212b201ecabd006e29ba01cc76b0cf206c41cf83c5057e0d1c1818dc50d2614d2017c01b0a4e2b8a00fc0050ed60e7c00182cd002618f44228853003e1a6c37c8535000e19840268039092a00bc1d68afd08e62bd201cc6270c7a000c2c381610cc2001416680131a0619bc5668abd150e2c1457783830bf20824123805b0c8e276c2cd928109ce00ac03d840705c500de63e8b04805f165c5654007800a214c0018cde800b0014003812708a200b44af8fd109a900b6310801b0c0d001e0018007005a18f40fe82cd002621840ff8345102a0e7c0d88355049e0afc3298ddd007e04941d8402d8006001400382cd002618f40ff81fd005a34cc017402d80360bc4016402f9c42249c0b58777024a085c385869323760a62016c45114de01c4014c15300130eb41d98ab2800f001400d800310922dfc00381f1004600a2003c00706860afc00288150036000c16680130c7a114414781fb08f2106414682f10b8a093c2e6895d128a3ec413f8c9902f61e1c06b836f06e227542e386dd1cdd001e002801b000621245bf800703e2008c303895d12be3f344db88b50012005408d85271152151417d401580362b8c2dc8a54801329ac52285e914bd001e002801b1da20014001845102360a3c00d8b7f002a1732002c005001214bc31e8003059a004c0fe8007005a0afc1ed83bf072a09fc23183b10c2a0c8c07b8658805b18f41668013000a0024001852f03fa001c1df885904fe0504231402b849e03cc23e80b70131009e27e90be803b03dc9274007800a00242978003059a004c31e81fd072a0efc1ed802b03463cd4003801d0092027200ec55b067602fc00c83f502da01fc02240079e6a130c42c8e210eee00743768e3b060a0c0c0038219049e006407b803d004d00ae31e8003000a002429781fd07b60b3400983bf072a130c015802f009200dc01686da805f00dc1df8395016a08fc0948079025e4afc0f091ad0032152c06c402d806e0efc6e0876512463b6c14d402b8986216471087770dda1be4003801d1c760c141bf8165049e006407b80791f69007671086ed000e0dcc92780f301ee04b409285488013007400482f1059a004c01587b704fd00ae001919f0c7a0b3400988611e962dca004c003003a467c313831b05d60bc431e84c3000a0b340098085001214cc431839503e20f6c01b8b3d047e1b5c55e83b300560dcc16189230cde224c7b980df0dda2c0c0ea839117dd00ae1788637059a004c1e68003233e166c01c802b0f5a14742f9402b8c4e0ecc0e98a57171a2c0a004c2eb010a0b340098003233e18f4261886110b22dcc1ca83bf03e20f6c30b801f0012012c3c38dfd0f4100760168003059a004c01783cd00560afc288827f08c60d1479e87f32226377495f801c805700141668013005e0f3401680030c7a068c029886307b600ac024c215047208dc3448129027100ae001802d000a0b34009802f0c7a068c029886303e22cf420e895f116a0f6c1ca83cd098606dc02480df01ee04b409481250cb208fc1bf8dc50056025463890ad1de2053402a92e906b20ecc0e08a4a80ab000c21d4049859a004c01783cd000a06dc001802d0c7a068c029886303e22cf420e895f07b60e5414e8721203e05c436d85050136012402a8a591496294c1458a5480ab22d429f92371515014e1e6839f1092007c0fe81b1177e031c19489231396093c04a803f0a0a0404013402f8c7a21841ed800503e20b3400983bf005a000c017827f08c601543f990c1214641ac219404b803e185c0048089044619bc93182c305ae0f54182402f805a18f4430800503e2000c017829500062dfc16680130c8a25747e6842315fa22a4561402f81aa00ba024c8b516220a4c539402f970a2db49308b80805b18f42618005059a004c016853310c60e541ed8049009625b43298195033a00bc1aa4049859a004c016863d0a66218c01b83db000a07c41ca8637000601242e580530db61a2c34391ef1c0a0b044088e4320de02fc0ec4053806e07c41ca86370a6602d411f812900f204bc93681e1142e006428f858f0b2220447784049859a004c016863d0a66218c00283db079a021411f86d7036e0b3400980050c7a130c016853310c60f6c042823f0dae13f401b81f1167a0e5431b83cd007219b43d6851d09e627cc3a380530b26163c0bd8445009212ea029c2cd0026001431e84c3005a14cc43183db010a08fc36b83cd072a00dc01c866d09e61d1c3d6880713e6147427e81f1167a113c22d8031097605ec024c09b009a189c57c864506b20ecc4af88b51fa2070c4108b2880731dec4fb8b8924960c0a01bc7210f66201a016c63d10b2007c43083db000a0b3400984c3005a00dc0c6864d02521b6c11f4037857e007c30b83db077e0e54004864d08c6156c111824c805f02fc037402d805a18f442c801f0c2e21841ed8005059a004c1df802f006e06f436d90d30d6e0a6c14e925b0b2a06fc096806307fa12e201bc2cd002618f4430800503e20f6c016802f10b2007c30b8395000602d41fe8037025201e4097813503c212ec25c8a171e1a0c14408829d203a46c201bc63d10c20f6c11f402f8c7a216400f861710c20f6c00281f1059a)))) (q (q (ReplayFast.packedGroup 6 0x133c24b8f8912be241c38988b50faa44bc12182cf06bd00de52b84cf12ba013c54d402f85660fac43b80c324ca154200ec45100062aac00f8077109a00b400e8b02805b10d4580401f88a22c1403b802d03e201dc00e804d15ca007c5818f0714ad00b60018aab160a01dc00e802d153600bc0f88a56805f013463e801d00ee0e2c572880f076e189c0d78b03157a010c1de834b1f9a26dc12f81d505223c4a016c003015a00b454d895d136e01fc5588023961610d4584401d80ee212403b885300362bdc026801d006a00bc2fd8037016d00765828077004600740268077005a25743b68060803b01dc2288853017601dc026801d004707c401140bb809a042454d406183e2018203fcce116010186011801d00fe2c2452c8a8900c20f8200ecaeb003a2b9a03fc5a3248a25744db8f7514ba01fc54640b795860f8c55f4077959a000c555804d0c4e0e042288007157a02dc0268381015a0eb42288077160202ec0a380fa816f000c5558ae5016e17ec02680fb000602ec1c083ad0c4e01d432380df12ba25a47e688810c964b2c0bd833124a221143be40bb817604160018aaa817702ec0268a9b02122ba405b80d48177013400d81051532042405d4105809a000c0828a9b02122a9a082cae5070201341d680fb0bf601dc2c540fb960a03ec566410198fa2af207dcae5003603ec57b40fd98fa017c037802907ad03ee02680b70bf60eec4078627035e191c1e9895d1f9a017c325856908ee3b8a030c06100fd013653781eb14de079402640f5959201c4568404d8c7a07f4001804d15562b3400d8af70c1e03d45728a5700462a1c1bd8283116a2c0c4af8845005903d630780f90c42008c122802d160a0dec01c88b3157a26dc215404d8862041c0268acd0702008c00d8623016e191c4af88b514ae06b40e181c11cce026c0a680fb01ea2bda07dca9b01ef191c1d580f1160503d631180b70c8e25a4440895f125a257442280f701ea2a5207bc38101de2c0207ac3a30c4618ec40b81b3153a2a5c7ef84770c260d740e488fe809b006c57b8a9b160a008c31180b715ca013452b40f38b462962026c71b027e15844dd89bd10fa0132078c38b12be40ec4b440ef875601da076c38b0bfe01da073c627075a13ea012c0251215037626980eb01d223fc43a85690e66145206dc3310609036606f83332319035e45f868081ab17f440683ad0c4e06bc1c091970c8e0a144af896911223f444408cab05a24b2a032c5a100c903161d0848e817f180c24440bd851e024a05dc01b15c502e6333840c816f06a404940b596b6024a057c1b5030d02b6093809280270b3400940a3879a265204fc87102e5027627a92111a310266273864712be022645a8fd10111025672b821a81234874520408b866a0ae487b8954811317b40984083871617e40ab8032810302041338eb281030df47b740338c4e00cc322407f8c4e17ec073407d8c4e264a037c62500dd01de31085a30ca901ce034890880e310840fc406f875e14aa029c4f500a501b645988b500d2488a028c5ff035a191c4af8969116a22047e180511f4501ae1dc810c80d33f344db88b080cb13bc30f4063876e03b4277807480c322cc02fcfcd136e1594712404b870a0ae402540078666001a02dc3c9065d015604d8a0280a7095c32340518712203c1d7825904c10136310855e80970ccc0784049927e158a022c4f10b9900f673388b512be16a42e9812a8073144c45d8046804b22d47e6802503a900262d1800880530eb41c186270c8a14ac01487eb12b900a61c186270782191200ec3bb07c5006614a864480130ecc0c288990b9e2be2003c18504e500162fe85ff168d000e00282cd00260064001863d000e252c0fe83c5049206c41904007803a0014166801300320e6c12480030012001c09381a90c46191c4ae895f1f9a00a40628ff48053006c014825314dd002631e801d0012217a00ec005059a004c00c824909da000c00e8845007a114200ec005059a004c00c824909da00245c881a90c460074062827716260dc200ec4510012000c011864712ba25a47e6888108be094c00e402995f6396c52a401d94e208845324019800618f40ff8009800a0b3438e8012800f205c1e68be707360324003836705d1001e064802b0ba2007400c400580060b3400287c7000e0024014845116062b945378acd150e087414180731352295c5778fcd06f2094a014c0070012000c0148ae514de2a1c581862703e20a3c4c14029800e0024572801f94ae2a1c1418b028013007c00287c7000618f4166804d007219840048acd15de00a4543807315ed00a631e8003003e00e4330804d000e002457785f9000a2bec8f180450051002600f863d000600e42c381610cc201343138bbf0c32001c00282cd0026340c18f8b030bfa00245668a87157a0e1c94b89db0056031c00c804b160a0f343d18a1912460124139820f02f6166c0ad928080930cc4024404b870e2bbc2ae87c70c7a3194028848d0b364a0437684fd00f6102425e847108f61602022c63d0836217a01cc01f03e201343138007000a21344ed8b03160a0abc4c94035877600d200fc0030c7a07f4003800500060b34009884d05f229bc5438a5716062c143138391003e2af463e8af700721dc43088dc102b2102c56d403f89de191a01ccb0514de) (q (ReplayFast.packedGroup 6 0x13bc81a406b93b600140f88b9080232a6c03286cb0022027c032808903d60ee492c85f0809b296c7338af2803f039c580401180ca1b2c00f8065000a027c0448011009a01aa00fc0890022019404f806b003e03140cf8091160503160628065011200442b089bb116a399c57740c5813e295a035c3b9059a273c526871b0ac200742ff88131f1226ec03584e70b3622d4562912f14060534453813a81532cb43e98c22803f001400f89da813f0194365808903ce022404f81e505121cda04fc089005e276a04ec005003e207400d8af70c4217f46228411013a2cfa048c0050c7a2632004c0091ccd014e0488005003e297457589e10c46014a048c0050bfe17ec59c4089811229ba034c06916b902260448a9a811f001452e40898fe20192013c0c709fa009a011c005004501fe00285ff0bf22cfa03dc00514e901d645a8f1d225d0196582800580060012003c39b041a17bc3fc8824800b2aac032863b0366001440b8075003a00bc054800720aa2bbc57b87a30d8a0c9c6d885b50bee06641254007800e295a03ac0070121013e00e804f15dd0196003807480c7257c1f58088800f01940f28065003a00140038063013e2bda031c007015217f4032801d0c32031c0848005102e018c0158a6f15ee189c1d686370f46286457787210d0226a44d98fcd120e074c46a83f90c8e05ec06f859b09ce46c42ca813707e201ec936406394de2bbc06b8a9a800f01940848381000a18840318a6f000e051c55e4063800a019405480c5021217f400e8a6f1536035403184e7011e2b6a021c3a1008624da032c06500920422032c0cb05121884076800502120e0431e80a90bfa276c0708a0b01a20abc323895f1fa2208441182a90e8e1bb4874807f08f60fcc1f58547093208d449e88af0e4e2a4c35d806481c30a242fe8621017a191c4b48881008e0aa454d842d1579032e14480c5815201c457740a9800a2114581409f8f4618dc0d888170a2e36c42da858f08f611f43b386a1208e1aec42184a8812f13f42ba40438492288404f4009916a025a002cb010196002400280a9021200740f28043018a243c48380e10b362bdc31d81b3102e145c6d8815108f611f40d08103127a496c51a86bb217503860f2857914ad03160f2804306720e0418e80b581c22bda054c0910012032c0848049051202a415780b481530a2405e8e7912d222040238fdf075602a40628abc800b002400281e501cf295c01e8aee800b02441578109000a032c05a80e58512012205ace7912d222047ef83ab0152016e1328048800b002416680050c7a006c05a80bd15ee0bc42e2810907020ce407780a90a123e041ab80c50093276c018c2ab150d0026002863d03fa002408480ed009229bc06583a5003a06c419c8381102e189c0ee8273121205ec498805b0c1a2bdc54386370a2e0a946d88a9b08ea11ec29c81a10e2600c4072840115b613bc26d4027804e11f407b405b8c4e07744878907081e2bba024ca6f019603b400e88f90e8e1c141d280c70952053408483390702077448588ed05ca080c116400994de042400485a30c420ce41d6814314ad00260768109019600741d284a9009229bc06583a5003a183431083390702077407382730012242406f817b1f9a262455e8a9b0a52016a024c621029a01245774109800a2b3202dc2a3058e016a024c5f90092103a07dca7d246a293207cc441145503de6fc85b307d6140c03d8b19208d03c649b81630cad03b60028278819718f40028862812300148dc407599be0016424884d020a001400e81f1005a2bdc5818a57160241543638aef0bee2b6a002c10510920012006c091176d0016426807503ce032c14489db0c4200341cb80ed000a13c4323895f160e396c52c40ed886a2c0a065c9db00ea079c05b80c30196487454440cb8ea22eac54340c3a43a2a2a03ac849109a2c0c5378b010bfa189c8b689b3120e032a016c02d1605004e1248397204e0d9c3a1400d9092004c0f58075001a2bdc0098011160610d4061401395362c0c0098aab14de030c45f916c80eb01d40f3807500222c0c5438a5701da07ac4ed40ed97561d44061c84d160101d65378a9b076e2c0c2fe80c314ae07c4157818f00e9030e5378a9b16062a1c4d889888177296c583803d15e502de17c89c314b616bc52c40ad9f3a399c5d9407fa1d23e4c2e08a3480c30b74897404b960213ac577402f820a07941bb8077005e018421a8a57160206b42298a87028e2af411e804a80c300bc2fe881d0c42007452b8a9b20aa0eac07b8aef01e213bc03083f880ef07941bb802f14ae01c4310801d160a2bbc1d780f107f212cc030c59b009f0c1c56d404d94ae2c141d789c10ac22a6a017c1e5005e2c0c021c8450aba3b444248acd14ae17fc267895f12d222d44768881140644bc733814d0136011c2ff8381003a2c0455e8aef067203b4077835b153600ac07c82b70a7608145438db904c60fd432f82de806f032438283a3200500be0f281eb17222c0c166801d0c2e00dc5698a5d0086166c2d085df005e2b7a021c01d099e257c4b488b51102399c0238af51586415c54682a50a822a8201bc01d0c2e0b342ae80370b3616842ce804323ca2b14017c769005d010e01c80430a822af2021c01d15de2a6c82b819e806f2b341d78381101e00dc52b81ad0bfe) (ReplayFast.packedGroup 6 0x189c0d785ff0716020c019864502aa053c00a895c8033299c2438a72802f0024032862500a606b42ff864512ba257c45a8e67225e05540a780150022001453780770d562bda00ac9b71f9a203c70e8e251e2603742a240138d5607f2004c0090032004c0118625002e17fc322895d12be26dc45a8fd100820114044893b009a2bdc00a861102b201fc4ee404d800a144c03392531399011631285ff0c8a25744db89df158248d428982891515010631285ff0c8a257c4b4888112ba26dc000800500b600b4729849701f60164144402d95a22b041998496802f008c31280090032000402285fd071a015c32286ed12be22d47e888210e8e00b41448af7002a145c308804d0b6a35b493f8629008205bc00b80d300020204523404d8c4a01142fe804c805b00640098023008a17f4312864512ba26dc00080788047002400c807100d217fc0358023011200b457b801b0a2e16d430881310b11004e00c8009000218f403880530bfe0e2c037807b0c4a19144af88b51fa2280c897809b029a004c044805705b6253405386ed0e8e276c91a8a811c2a21dc3148a7f09ee39da009c5ff0c4a19144af88b51406026c1a58011078a000431e89df0fa648d45748a8b0492004c3d4807d053101ee004801900e2014c03785ff00d602240168af70036145c2da8611121a04c4870807a8113004414483971356133a037c38b0bfe004403780230c4a015c32286ed12be22d47e88a031276026c4ee902700ff48d4544402380460a2400289e11612397c546406f8bfe004403586250c8a25744af89b7116a280c4ef8b07014a2a2c144899b12a501ae0028b0a809b19144af8fd11276000452c40458002296a00cc04d0c4a00640388853008a17fc322895d12be26dc45a8a03013602c491a87d30222004414490270a261c1455b404590a601ac044885300d60a24022895d136e144c55e406b80024964447405b939e011c4e64019809a01c402989db0fa61894000861b0022000431e801915c9014e0008a56809b01a402d807110a6013400080050512133c08d805315862c244b088f9066a111a02dc06900e2010c026c5ff000a278454684f10165010e00080110c7a0064029402d800a18844f092351519006640a8705008607ea004c00100122cf400880190c4a19144af8969116a2204016838b140644bc733809b009a0bcc02b8e5311161bb43e78a83204e04ea016c001001200640168a52808706cc1e28249072e409c1bf80cf058a28ec1f3402d80022cf4312864512be22d40c4804c80330024034804300d622f44da80050eb62c2a004c00100b618940168009012200641c0826d04c201bc4879259120e011200cc001052a016c01680090c4a02440008a4b149a498403f40098032002426780ab12b900663128001003225744db80798a26292a00cc001003100b602d8625005a01e4048c289000217fc322895f116a44bc73382f3246a2a0a03cc02d00b601e4144808880ff214c52c40798002270a016c0790aba016c312802d012200244ea8ac9246a01fc541409180e200b42ae807f0002016c4e180898c4a000430d407f80020044002863d0492214c47c925f06c647741a4807d93ce0caa03cc3d100e1010e002804280b70004002805b05120332038c001237101ae144800100fe001405689e080d30004047405b8002001452e804380122bd2016c00100362cd40168af70c4219144af88b50086006c57b8001009a01c452989d50fa62b82021c001000a1394038809c805b000459a802b0c4a19144ae895f136e22d40168381075e10940378f890f0e0cc438980150a262af43e28010802b00041448014805b00ac0168853003f000400f403b8002196a016c001166a1894322895f116a02a407c402b8002014a014c8ed1bf20b846e0400180ca0004085802b0052041455e803901c900ae000810b00520414024863d00520f44000810b03fe0a240158011085a00b2014c00102160abc000806500562b34581807d005100ae01d80110002042c02d80010216006c57b803b00ca000c05e802b008617ec5538039156d010e1d783d30f2a2af2015c001021600ec024802b002202bc1e3402b80760f44015403b959a00ec4298abd00ca00045808493137e231c4aa8028807700a40088f4b00c900ae65d80008053079c5374027800a2e42010c6e10c9100064ed800103ca29ba000c021013e00a400080650c4a276c00e801115ee009c56d8423011100a603280210a0218940018aab16062bbc34089a900d226ca010c9db03ca29bc4ed8011003a031c1b883a500d6000401580210ed240bc823816315ee145c2da927f094e01e409b40218042019402183af0022276c00e803700d6189400180c715562a1c1c08029103e0c9428280d9157900064ed802f14de00ec4ed8065003a186400180c700d600440008043020203c40d3809715b61684048809f8bfa2c0a021c9db03e22b32000c03b13b6019400e8619000607c40088501018a04041e28001034e027c577400182d2000402140c5800603d4552403b93b600bc53789db003a031c0328011006e03140358003007631f40158371208e104c55e40cb803a166c2d082b315b50246008809109ad031603289db003a004401b81f10042000c0088acd15de167404f8029070229e204fc01103f2024607e895c8113))) (q (q (ReplayFast.packedGroup 6 0x3f340154037875a20bc0138b0103062aac00183ef1182242c44d87d90c620cc455e81d30792353a00dcacd105e009c580818315562bbc00d919915ee0cdc55e87b7005a09fc08340338066295c0d889db105e009c5808acd070e000401e801f01a2282c1d08277079a09242f79003029a2c4c3fc8aab10321d440458abc8067276c56683ad105e009c580818305562aac543839b003e089c01691fa805329bc07189da804f009c582401f9726276a00bc34d0cae010434a90230d0a1b3c3fc400f8cae092438283a3015e202a006c1cf001e00341d481f7159a007c3b688b3121226a400b8d06801f07cc019802903e600cc00790b5045500ce019800f005a2aaa01ac8c11f9a084448480fe806707dc566400d8c6620bc01a81cf000213fc0f980371496004c82a8abf157207dc2df803300222b344dd88c103460754075800c806f0e3431982550752182c0fb8acd008e3194199843d12123ffc6f083690e961d547e683170dbe1a9c04681d4805307dc526400f800203240f98abd14ae0e1c6328fff0dda003c01487f1198a2a3a014c38718ca3ffc376894d0e8e0e6c13d824306e60c5c45989091a0e226c0a680da801b07cc006801302ce292a006cf130a8a000427f81f3001a00a44858047157900a63538fd10d0200dc52980e90e2a182c014894c806f1e1c00080330b6210da006c037160607cc022800d14ad01162df8b00803318ac00c4043866e21b200ac0150005010633680b880171814005403f89c6175426f403d80922b3201bc00303da211c0008037004100ee42880028073100c56d40338c22182c1c988b51fa204c40e18fff0bd615c2017c0a11fe900b61a2848a805722947a388e4805301d426340279096000a012c1ed0005004e009809480470cdc15d801c80432c1400fca9b0fe229ba00dc01b14ae2bbc00f800300420a2c2758aab160a2af4011864f1535008e00f800300422c143c588368043007c3e3801b14ae00840a683850c5a0eb41e88aef00960a2c5558847157a2c0c497919913520cc47e680a3050e041a010c38515de167c30281c1116e211c4a080bf1605007e2658002803b295c00dc1f3000500663c583af02bd005e72789a0802b2b3442b8b008027182c2744011877618cc1f789bb118215140e98787098100060008092801f0d847af40098c56203c0d6860b0c123f344db8e251c3a1514789856909a623fa002c3ad0c160e144d08273004a2422001caff0003000c5558053000a41542ff8001003a00242cd800f0c220c1c00885170262257c02780650c4a00fa008cadb0b422bda007c053000a003682a8aee800b003c5814001801e00240008065000a014c581800d00222bdc009861102b21b0a009c0110512415490e8a8280231684312859b010e2b6c30885ff07d60264112400d80a60024007800100ca001458190550c4a003457b85ff13aa18442fb815908162742006c5ff0b3615748f889d5044a18441f58098800b019402989db0fa62b92000c00f0012166c00985ff000a004400a800105122bdc02086110a2e00342fb81310d86474a000c5ff0b3600042ae82f10e562c1c3088063024500560098005002200f42d185ab05122bdc00a80170bee1d448e98bab14fd005e06189de802b000405d89d515062bc45d540118036004457b4005802600145b98ea5002a00ac0ba8af68027000405b40119e72168c3e98ae6801f004c4298009002e007400f80110032008c30b84fd07d63704042800f0042088a011cadb0b562c0200cced10011005e0098853002600441df80090046009c00c801705120104312828915ee145c01c86170bfe20542cd8011007606cc31c85f5055e11ec23e864712be22d4897814d00ba15541fa90bb125228ec95081cb0d7a3c5200cc01505120062013c00101e60a240168a47071203cc19e808f0356292c52c82b909260cd42d589bb0052293a011c01307322054004859b004618940138289006600e430b8af7008218340174041800219ea01cc01b017a275c90c8a848067009c0098399102a00242cd80010356184c016860d067a00be28b803b0366066c31c85f5230e11ec29b402d80362952013c0170011008e00980430033000400280cc802b00142d18b08802700240088065002601c400e8037159a009c00a80530bfe2bdc00c832d029a06041998abc803317fc1d78381101e2a1c55e8aef0572011c199815704ba018200ac0010b3a00e45258ab90ed20052009c0650c4a002400880530bfe0e2c038801300321da400a8af70d560cb40a68a6f00da070200ac02f14de17fc02f801501950066566805300ca01c400e8011006e00243128011002e2bdc3558b01150e29bc840807300a1005e2ae8ed0802700440388009000218f4043801315ed00564598054801300440048017002a008c407862500a606b42ff838b0c8a257401980410c4a17fc322895f116a399c7e8801d000a00b400c893b1ca601dc24b8ac915960f94567403380a617fc01186250c8a25741c581ad101e005400b8009002200cc020c041076a0ae47c488fd0e26090c3ea8a6e808307ac532403380a617fc01186250c8a257c45a912f029a399c4b4888112ba26dc00b8abd24c2144c0238acf15920cb456540238012005c00a8069071617fc0028ac314ea07ac3118ad30fce236200ac06500a6) (ReplayFast.packedGroup 4 0x242c7e689b7116a389470e900502f603ac3c385b100162bba00dc007074e2b3200ac00d14de004c41790b5004100460068a6f0012004c4178007159a008400a8b03003a000c0088aef20aa09d2006ca6f002620bc0018007159a2af400d8b0100762c0c010802313b607cc0068a5707f62a1a011c007159a2af4537800104d20aac7e68a87121209240238aab006a3fd40688a56803729bc0098007159a000c0f7878d0f42295c0f980288027001c00280028013001c0018009000b2c14423800480132bdc0098b01105e29bc0038acd004231f455e8009002b276c15590b5150d002600181f314ae00ec581800d00122a1a009c82f14de001c56684431556008463e864f1579001e001813d00060f4400a800700262bdc0e78d0f03ee00a2009c007000604f400181f514ae2154581839307a20054008801315de2aac49789771352384455e4007960a213c001400596062b340018001105e009c580800514de06cc1e7802513b600f400f81e914ae182c0038aab1ff61d442a19055135226cc21e814d126221fc55e82932162026c087811d0e2600fc00d80b515dd006e0018001009609c401c400784920e6c4e58006800b2c0c566882f004e2c041d68033003a060c555801b0a4a00dc57b862d0046001455e8331005a2a1c24286091536)) (q (ReplayFast.packedGroup 3 0x2c5808007159a0024000838500262bdc221900700322aac4dd8331057e330c01e801f001e0844581401393b6004c0058b010c5e001c56683af001206cc00180010906066c00a8909121626dc7e89005106a15843c386a70f121c5454d85b100222bbc5818e670a0e20545558921150d00560038acd0f9e420419884b11555004e0058b010c5e00240038acd116622d44db890b200a401c3e7878715ee0cc4060400b8012001c006800a802325347ff888b0b79003601280088017000401e8017003d002600a8a87002200341868a6f0012004c417855d0c62001c566800300420aac4ed81f310a2295c580801b1212) (ReplayFast.packedGroup 2 0x38003000a002c55e8009000e2b340018001160607a44288a5716020e140214001801a276c0038acd006200344ed8007159a0aa454d800b157a00240018001090607a41248a57001e011c0178aaa801f18bc1d78909121626dc45a8fd1200a20d43c886a70e2a0042005c009000607b400480030872)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok47004 : (runProg 6 (evenMask 217) (s47004,get4 s47004 0) p47004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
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
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h56 h64 h76 h80 h83 h88 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have u84 := (R (R (R (R (R Z4948 u12 12) u20 20) u56 56) u76 76) u120 120)
  have u39 := (R (R (R (R (R Z5032 u12 12) u56 56) u76 76) u103 103) u120 120)
  have good : Claims4 f s47004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3095 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 (R Z829 u76 76) 80),Z4782,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1765,Z5608,Z1765,Z1765⟩,⟨(R u45 Z2334 45),Z6574,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z180,Z3339,Z180,Z180⟩,⟨Z1148,(R (R Z4957 u12 12) u76 76),Z1148,Z1148⟩,⟨(R (R Z1920 u97 97) u103 103),Z5994,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2530 49),(R Z6810 u83 83),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3593,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1354,(R (R (R (R Z5051 u12 12) u56 56) u76 76) u120 120),Z1354,Z1354⟩,⟨Z2074,Z6148,Z2074,Z2074⟩,⟨Z2778,Z7150,Z2778,Z2778⟩⟩,⟨⟨Z528,Z3811,Z528,Z528⟩,⟨(R u29 Z1501 29),(R (R Z5307 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2229,Z6378,Z2229,Z2229⟩,⟨Z2996,Z7705,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3181 u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z934 u81 81),Z4837,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1823,(R (R Z5713 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u45 Z2383 45),Z6610,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z257,Z3395,Z257,Z257⟩,⟨(R (R Z1199 u83 83) u88 88),(R (R Z4978 u12 12) u76 76),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z1957,Z6022,Z1957,Z1957⟩,⟨(R u49 Z2577 49),Z6887,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3642,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1396,(R (R Z5123 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u109 Z2128 109),Z6196,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2831,Z7318,Z2831,Z2831⟩⟩,⟨⟨(R Z560 u76 76),Z3860,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1534 93),Z5464,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2247,(R Z6420 u83 83),Z2247,Z2247⟩,⟨Z3030,Z7773,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3255,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4901,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1845,Z5799,Z1845,Z1845⟩,⟨(R Z2456 u64 64),Z6656,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z285,Z3462,Z285,Z285⟩,⟨(R u93 Z1286 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6072,Z1976,Z1976⟩,⟨Z2628,Z7013,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3710,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5180,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2173,(R Z6242 u83 83),Z2173,Z2173⟩,⟨(R u113 Z2934 113),Z7515,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z694 u16 16),Z3886,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1582 93),Z5518,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2282,Z6498,Z2282,Z2282⟩,⟨Z3049,Z7846,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 (R Z3315 u120 120) 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1106 24),(R (R Z4923 u12 12) u76 76),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1861,Z5938,Z1861,Z1861⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6692,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z308,Z3521,Z308,Z308⟩,⟨Z1330,(R (R Z5022 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u39 Z2001 39),Z6114,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2708 113),Z7088,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z491,Z3760,Z491,Z491⟩,⟨(R u93 Z1484 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2197,Z6280,Z2197,Z2197⟩,⟨Z2978,Z7539,Z2978,Z2978⟩⟩,⟨⟨Z768,(R (R Z4750 u12 12) u76 76),Z768,Z768⟩,⟨(R Z1733 u33 33),Z5545,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u109 Z2317 109),Z6538,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3102,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z4804,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1800,Z5652,Z1800,Z1800⟩,⟨(R u45 Z2338 45),Z6582,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z194,Z3353,Z194,Z194⟩,⟨(R u24 Z1154 24),(R (R Z4963 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1937,Z6001,Z1937,Z1937⟩,⟨(R u113 Z2550 113),Z6839,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3614,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1358,(R (R Z5055 u12 12) u76 76),Z1358,Z1358⟩,⟨(R (R Z2080 u103 103) u120 120),Z6156,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z2782 u120 120),Z7205,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z534 u12 12),Z3825,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1505 29),Z5418,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2233,Z6386,Z2233,Z2233⟩,⟨Z3000,Z7725,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3196 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z4849,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1827,Z5751,Z1827,Z1827⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6620,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z263,Z3417,Z263,Z263⟩,⟨(R u24 Z1209 24),(R (R Z4985 u12 12) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1963,Z6036,Z1963,Z1963⟩,⟨(R u49 Z2587 49),Z6910,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3649,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1409,Z5136,Z1409,Z1409⟩,⟨Z2146,Z6204,Z2146,Z2146⟩,⟨(R (R Z2837 u103 103) u120 120),Z7370,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z564,Z3873,Z564,Z564⟩,⟨(R u29 Z1554 29),Z5474,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2254,(R Z6426 u83 83),Z2254,Z2254⟩,⟨Z3034,Z7797,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3294 128),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,(R (R Z5812 u56 56) u120 120),Z1849,Z1849⟩,⟨(R (R Z2460 u16 16) u64 64),Z6664,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z289,Z3488,Z289,Z289⟩,⟨(R u93 Z1299 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1984 39),Z6080,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2653 u20 20) u56 56),Z7019,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3725,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1444 84),Z5191,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2178,Z6256,Z2178,Z2178⟩,⟨Z2952,Z7524,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4737 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1592 93),Z5526,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2293 u76 76),Z6506,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3054⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3319,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1114,(R (R Z4927 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1865,Z5958,Z1865,Z1865⟩,⟨(R u113 Z2511 113),Z6704,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3550,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1336,(R (R Z5027 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u39 Z2031 39),(R Z6120 u83 83),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2720 113),Z7093,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z503,Z3764,Z503,Z503⟩,⟨(R u93 Z1488 93),Z5245,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2205,(R Z6350 u83 83),Z2205,Z2205⟩,⟨Z2984,Z7543,Z2984,Z2984⟩⟩,⟨⟨(R u80 Z807 80),Z4758,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1737 u33 33),Z5556,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u109 Z2321 109),Z6546,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 (R u29 Z3124 29) 45),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z922 84),Z4814,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5669,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u109 Z2360 109),Z6590,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3365,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,(R (R Z4968 u12 12) u76 76),Z1164,Z1164⟩,⟨Z1946,Z6006,Z1946,Z1946⟩,⟨(R u113 Z2554 113),Z6848,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z357,Z3619,Z357,Z357⟩,⟨Z1369,(R (R Z5069 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u45 Z2084 45),Z6164,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2786 u120 120),Z7265,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z550,Z3848,Z550,Z550⟩,⟨(R u29 Z1509 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2237,Z6394,Z2237,Z2237⟩,⟨Z3012,Z7741,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3232 u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1030 84),(R (R Z4864 u56 56) u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1831,Z5772,Z1831,Z1831⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6634,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z270,Z3430,Z270,Z270⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R Z4990 u12 12) u76 76),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z1967,(R Z6050 u83 83),Z1967,Z1967⟩,⟨(R u49 Z2591 49),Z6951,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z392,Z3680,Z392,Z392⟩,⟨Z1413,Z5150,Z1413,Z1413⟩,⟨Z2152,Z6212,Z2152,Z2152⟩,⟨(R u49 Z2895 49),(R Z7493 u83 83),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3877,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),Z5479,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2269,(R Z6434 u83 83),Z2269,Z2269⟩,⟨Z3041,Z7805,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 Z3302 128),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R (R Z5849 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u128 Z2478 128),Z6676,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z293,Z3495,Z293,Z293⟩,⟨Z1311,(R (R Z5010 u12 12) u76 76),Z1311,Z1311⟩,⟨(R u39 Z1990 39),Z6088,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u84 Z2664 84),Z7054,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z466,Z3733,Z466,Z466⟩,⟨Z1452,Z5213,Z1452,Z1452⟩,⟨Z2183,Z6264,Z2183,Z2183⟩,⟨Z2959,Z7529,Z2959,Z2959⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4741 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,Z5530,Z1606,Z1606⟩,⟨(R u45 Z2299 45),Z6516,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3062⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3325,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1139,(R (R Z4934 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1869,Z5966,Z1869,Z1869⟩,⟨Z2522,Z6740,Z2522,Z2522⟩⟩,⟨⟨Z328,Z3574,Z328,Z328⟩,⟨Z1344,(R (R Z5039 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u39 Z2039 39),Z6132,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2751,Z7121,Z2751,Z2751⟩⟩,⟨⟨(R Z507 u76 76),Z3773,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1492 93),Z5271,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2217,Z6365,Z2217,Z2217⟩,⟨Z2988,Z7553,Z2988,Z2988⟩⟩,⟨⟨(R u80 Z817 80),Z4769,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1754,(R (R Z5581 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u109 Z2325 109),Z6554,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3087⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u109 (R u93 Z3150 93) 109),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z926,(R (R Z4822 u56 56) u120 120),Z926,Z926⟩,⟨Z1819,(R (R Z5694 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u109 Z2364 109),Z6602,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z244,Z3375,Z244,Z244⟩,⟨(R (R Z1195 u83 83) u88 88),(R (R Z4973 u12 12) u76 76),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z1951,Z6014,Z1951,Z1951⟩,⟨(R u113 Z2558 113),Z6860,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3635,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1377,Z5103,Z1377,Z1377⟩,⟨(R u109 Z2115 109),(R Z6182 u83 83),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u39 Z2804 39),Z7311,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z556,Z3854,Z556,Z556⟩,⟨(R u93 Z1530 93),Z5441,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2241,(R Z6412 u83 83),Z2241,Z2241⟩,⟨Z3023,Z7761,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3242 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 (R Z1037 u83 83) 84) u88 88),Z4888,(R (R u84 (R Z1037 u83 83) 84) u88 88),(R (R u84 (R Z1037 u83 83) 84) u88 88)⟩,⟨Z1835,Z5786,Z1835,Z1835⟩,⟨(R u109 Z2421 109),Z6644,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z281,Z3455,Z281,Z281⟩,⟨(R u29 Z1255 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z6064,Z1972,Z1972⟩,⟨(R u113 Z2612 113),Z6993,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z406,Z3704,Z406,Z406⟩,⟨Z1426,Z5164,Z1426,Z1426⟩,⟨Z2164,Z6222,Z2164,Z2164⟩,⟨(R u113 Z2921 113),(R Z7498 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z671,Z3881,Z671,Z671⟩,⟨(R u29 Z1568 29),Z5508,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2274,(R Z6442 u83 83),Z2274,Z2274⟩,⟨Z3045,Z7813,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u128 (R Z3311 u120 120) 128),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1098 24),(R (R Z4918 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1857,(R (R Z5870 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u49 Z2490 49),Z6682,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z297,Z3501,Z297,Z297⟩,⟨Z1323,(R (R Z5015 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u39 Z1996 39),Z6096,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u84 Z2674 84),Z7084,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z481 u12 12),Z3739,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1468 29),Z5220,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2187,Z6272,Z2187,Z2187⟩,⟨Z2970,Z7534,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4746 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u128 Z1645 128),(R (R Z5538 u56 56) u120 120),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u109 Z2313 109),Z6526,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3072⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3331,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1144 u88 88),(R (R Z4953 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5980 u83 83),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2526 49),Z6770,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z334,Z3585,Z334,Z334⟩,⟨Z1349,(R (R Z5044 u12 12) u76 76),Z1349,Z1349⟩,⟨(R Z2056 u56 56),Z6140,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2768,Z7138,Z2768,Z2768⟩⟩,⟨⟨(R Z511 u76 76),Z3795,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1496 93),Z5295,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2222,Z6370,Z2222,Z2222⟩,⟨Z2992,(R Z7605 u83 83),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4775,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R Z1760 u97 97),Z5589,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u45 Z2330 45),Z6562,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3091 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3096 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,Z4799,Z883,Z883⟩,⟨(R u39 Z1770 39),Z5623,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u45 Z2335 45),Z6576,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3341,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u24 Z1149 24),(R (R Z4959 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨(R u49 Z2531 49),(R Z6811 u83 83),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3594,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1355,(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),Z1355,Z1355⟩,⟨(R (R Z2077 u103 103) u120 120),Z6150,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2779,Z7152,Z2779,Z2779⟩⟩,⟨⟨Z530,Z3813,Z530,Z530⟩,⟨(R u29 Z1502 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2230,Z6380,Z2230,Z2230⟩,⟨Z2997,Z7706,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3182 u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z953,Z4840,Z953,Z953⟩,⟨Z1824,(R (R Z5721 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6612,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z258,Z3399,Z258,Z258⟩,⟨(R Z1200 u83 83),(R (R Z4979 u12 12) u76 76),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z1960,Z6024,Z1960,Z1960⟩,⟨(R u49 Z2578 49),Z6893,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z380,Z3644,Z380,Z380⟩,⟨Z1402,Z5128,Z1402,Z1402⟩,⟨(R Z2133 u97 97),Z6198,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7323 u83 83),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z561 u76 76),Z3861,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1535 93),Z5466,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2248,(R Z6422 u83 83),Z2248,Z2248⟩,⟨Z3031,Z7776,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3263,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z4903,Z1042,Z1042⟩,⟨Z1846,Z5800,Z1846,Z1846⟩,⟨(R Z2457 u16 16),Z6658,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z286,Z3463,Z286,Z286⟩,⟨(R u93 Z1287 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1978 39),Z6074,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2650 u20 20) u56 56),Z7014,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3715,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1440,(R (R Z5188 u56 56) u120 120),Z1440,Z1440⟩,⟨Z2175,(R Z6244 u83 83),Z2175,Z2175⟩,⟨(R u113 Z2939 113),Z7516,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4733 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1583 93),Z5519,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2290 u76 76),Z6500,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3050⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 (R Z3316 u120 120) 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),(R (R Z4924 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1862,Z5947,Z1862,Z1862⟩,⟨(R u113 Z2506 113),Z6694,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3545,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1332,(R (R Z5023 u12 12) u76 76),Z1332,Z1332⟩,⟨(R u39 Z2002 39),Z6115,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2713 113),Z7089,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z492,Z3761,Z492,Z492⟩,⟨(R u93 Z1485 93),Z5237,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨Z2979,Z7540,Z2979,Z2979⟩⟩,⟨⟨Z776,Z4751,Z776,Z776⟩,⟨(R Z1734 u33 33),(R (R Z5547 u56 56) u120 120),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u109 Z2318 109),Z6540,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3105,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z4809 u56 56) u120 120),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1811,Z5663,Z1811,Z1811⟩,⟨(R u45 Z2339 45),Z6584,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3355,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1155 24),(R (R Z4964 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1940,Z6002,Z1940,Z1940⟩,⟨(R u113 Z2551 113),Z6840,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,Z3615,Z353,Z353⟩,⟨Z1359,(R (R Z5056 u12 12) u76 76),Z1359,Z1359⟩,⟨(R (R Z2081 u103 103) u120 120),Z6158,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2783 u120 120),Z7206,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z536 u12 12),Z3830,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1506 29),Z5421,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2234,Z6388,Z2234,Z2234⟩,⟨Z3005,Z7733,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3198 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z4852,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1828,Z5752,Z1828,Z1828⟩,⟨(R u45 Z2394 45),Z6624,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z267,Z3422,Z267,Z267⟩,⟨(R u24 Z1215 24),(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1964,Z6038,Z1964,Z1964⟩,⟨(R u49 Z2588 49),Z6924,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z386,Z3651,Z386,Z386⟩,⟨(R Z1410 u83 83),Z5137,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2147,Z6206,Z2147,Z2147⟩,⟨(R (R Z2838 u103 103) u120 120),Z7371,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z618,Z3874,Z618,Z618⟩,⟨(R u29 Z1555 29),Z5476,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2259,(R Z6428 u83 83),Z2259,Z2259⟩,⟨Z3035,Z7799,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u128 Z3296 128),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R (R Z5813 u56 56) u120 120),Z1850,Z1850⟩,⟨(R (R Z2461 u16 16) u64 64),Z6666,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z290,Z3489,Z290,Z290⟩,⟨(R Z1304 u81 81),(R (R Z5006 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1986 39),Z6082,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R (R Z2654 u20 20) u56 56),Z7029,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z455,Z3726,Z455,Z455⟩,⟨Z1446,Z5192,Z1446,Z1446⟩,⟨Z2179,Z6258,Z2179,Z2179⟩,⟨Z2953,Z7525,Z2953,Z2953⟩⟩,⟨⟨Z715,(R (R Z4738 u12 12) u76 76),Z715,Z715⟩,⟨(R u93 Z1593 93),Z5527,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2294 u76 76),Z6508,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3056⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨Z1127,(R (R Z4928 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1866,Z5960,Z1866,Z1866⟩,⟨(R u113 Z2512 113),Z6713,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3555,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1341,(R (R Z5028 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u39 Z2032 39),Z6126,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2731,(R Z7099 u83 83),Z2731,Z2731⟩⟩,⟨⟨Z504,Z3765,Z504,Z504⟩,⟨(R u93 Z1489 93),Z5251,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2209,(R Z6352 u83 83),Z2209,Z2209⟩,⟨Z2985,Z7544,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4764 u56 56) u120 120),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1749,(R (R Z5568 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u109 Z2322 109),Z6548,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u29 Z3125 29) 45),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z923 84),Z4816,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1815 u97 97),Z5670,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u109 Z2361 109),Z6592,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3366,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1165,(R (R Z4969 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1947,Z6008,Z1947,Z1947⟩,⟨(R u113 Z2555 113),Z6849,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3620,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1370,Z5092,Z1370,Z1370⟩,⟨(R u45 Z2090 45),Z6172,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2787,Z7285,Z2787,Z2787⟩⟩,⟨⟨Z551,Z3849,Z551,Z551⟩,⟨(R u29 Z1510 29),Z5434,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2238,Z6396,Z2238,Z2238⟩,⟨Z3015,Z7742,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3234 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1031 84),Z4865,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1832,(R (R Z5783 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u45 Z2398 45),Z6636,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z275,Z3451,Z275,Z275⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R Z4991 u12 12) u76 76),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨Z1968,(R Z6052 u83 83),Z1968,Z1968⟩,⟨(R u113 Z2602 113),Z6952,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3682,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1414,(R (R Z5153 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2154,Z6214,Z2154,Z2154⟩,⟨(R u49 Z2907 49),(R Z7494 u83 83),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3878,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z5493,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2270,(R Z6436 u83 83),Z2270,Z2270⟩,⟨Z3042,Z7806,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3303 128),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1091 u81 81),(R (R Z4914 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1854,Z5850,Z1854,Z1854⟩,⟨(R u80 Z2479 80),Z6678,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z294,Z3496,Z294,Z294⟩,⟨Z1315,(R (R Z5011 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u39 Z1993 39),Z6090,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2668,Z7060,Z2668,Z2668⟩⟩,⟨⟨Z469,Z3735,Z469,Z469⟩,⟨(R u84 Z1454 84),Z5215,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2184,Z6266,Z2184,Z2184⟩,⟨Z2962,Z7531,Z2962,Z2962⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4742 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u24 Z1617 24),Z5531,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u45 Z2302 45),Z6518,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3066⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3326,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1140,(R (R Z4935 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1870,Z5968,Z1870,Z1870⟩,⟨(R u49 Z2523 49),Z6741,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z329,Z3575,Z329,Z329⟩,⟨Z1345,(R (R Z5040 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2041,Z6134,Z2041,Z2041⟩,⟨Z2752,Z7129,Z2752,Z2752⟩⟩,⟨⟨(R Z508 u76 76),Z3774,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1493 93),Z5275,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2219,Z6366,Z2219,Z2219⟩,⟨Z2989,Z7554,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z818 80),Z4770,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1755,(R (R Z5583 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u109 Z2326 109),Z6556,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3088⟩⟩⟩,⟨⟨⟨⟨Z35,(R u109 (R u93 Z3151 93) 109),Z35,Z35⟩,⟨Z927,Z4824,Z927,Z927⟩,⟨Z1820,Z5695,Z1820,Z1820⟩,⟨(R u109 Z2365 109),Z6604,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z247,Z3382,Z247,Z247⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z1953,Z6016,Z1953,Z1953⟩,⟨Z2574,Z6861,Z2574,Z2574⟩⟩,⟨⟨Z366,Z3637,Z366,Z366⟩,⟨Z1380,Z5105,Z1380,Z1380⟩,⟨(R u109 Z2116 109),(R Z6184 u83 83),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u39 Z2807 39),Z7312,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z557,Z3855,Z557,Z557⟩,⟨(R u93 Z1531 93),Z5444,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2242,(R Z6414 u83 83),Z2242,Z2242⟩,⟨Z3026,Z7769,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3245 128),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 (R Z1038 u83 83) 84) u88 88),(R (R Z4890 u56 56) u120 120),(R (R u84 (R Z1038 u83 83) 84) u88 88),(R (R u84 (R Z1038 u83 83) 84) u88 88)⟩,⟨Z1836,Z5787,Z1836,Z1836⟩,⟨(R u109 Z2424 109),Z6646,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z282,Z3456,Z282,Z282⟩,⟨(R u29 Z1266 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1973,Z6066,Z1973,Z1973⟩,⟨(R u113 Z2613 113),Z6994,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3706,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5174 u56 56) u120 120),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2166,Z6224,Z2166,Z2166⟩,⟨(R u113 Z2927 113),(R Z7499 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z688,Z3882,Z688,Z688⟩,⟨(R u29 Z1569 29),Z5509,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2276,(R Z6444 u83 83),Z2276,Z2276⟩,⟨Z3046,Z7825,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u128 (R Z3312 u120 120) 128),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1099 24),(R (R Z4919 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1858,Z5875,Z1858,Z1858⟩,⟨(R u49 Z2491 49),Z6683,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z298,Z3503,Z298,Z298⟩,⟨Z1327,(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),Z1327,Z1327⟩,⟨(R u39 Z1998 39),Z6106,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2675 u120 120),Z7085,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z482 u12 12),Z3756,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u29 Z1473 29),Z5223,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2188,Z6274,Z2188,Z2188⟩,⟨Z2973,Z7535,Z2973,Z2973⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5539,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2314 109),Z6528,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨Z174,Z3333,Z174,Z174⟩,⟨(R Z1145 u88 88),(R (R Z4954 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z5986,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2527 49),Z6772,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z340,Z3586,Z340,Z340⟩,⟨Z1350,(R (R Z5045 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2067,Z6142,Z2067,Z2067⟩,⟨Z2769,Z7145,Z2769,Z2769⟩⟩,⟨⟨Z512,Z3797,Z512,Z512⟩,⟨(R u93 Z1497 93),Z5296,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2223,Z6372,Z2223,Z2223⟩,⟨Z2993,(R Z7608 u83 83),Z2993,Z2993⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4777,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R Z1761 u97 97),Z5592,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u45 Z2331 45),Z6564,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3097 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z904 u17 17) u20 20),Z4801,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),(R (R Z5648 u56 56) u120 120),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u45 Z2336 45),Z6578,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3351,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u24 Z1151 24),(R (R Z4960 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1934,Z5998,Z1934,Z1934⟩,⟨(R u49 Z2532 49),Z6831,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3595,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1356,(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),Z1356,Z1356⟩,⟨(R Z2078 u103 103),Z6152,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2780,Z7153,Z2780,Z2780⟩⟩,⟨⟨Z531,Z3816,Z531,Z531⟩,⟨(R u29 Z1503 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2231,Z6382,Z2231,Z2231⟩,⟨Z2998,Z7709,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3183,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z4845 u56 56) u120 120),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1825,Z5736,Z1825,Z1825⟩,⟨(R u45 Z2385 45),Z6614,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z261,Z3405,Z261,Z261⟩,⟨(R u24 Z1203 24),(R (R Z4980 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1961,Z6030,Z1961,Z1961⟩,⟨(R u49 Z2579 49),Z6894,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3645,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1407 u83 83),Z5131,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2136,Z6200,Z2136,Z2136⟩,⟨(R Z2835 u120 120),(R Z7324 u83 83),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z562 u76 76),Z3866,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1536 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2250,(R Z6423 u83 83),Z2250,Z2250⟩,⟨Z3032,Z7777,Z3032,Z3032⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3291 128),Z87,Z87⟩,⟨(R u29 Z1044 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5801,Z1847,Z1847⟩,⟨(R (R Z2458 u16 16) u64 64),Z6660,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z287,Z3464,Z287,Z287⟩,⟨(R u93 Z1292 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1982 39),Z6076,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7016,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3716,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1441 84),(R (R Z5189 u56 56) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2176,Z6252,Z2176,Z2176⟩,⟨Z2942,Z7522,Z2942,Z2942⟩⟩,⟨⟨Z696,(R (R Z4734 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1590 93),Z5522,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2291 u76 76),Z6502,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3051⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3317,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1108 24),(R (R Z4925 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1863,Z5954,Z1863,Z1863⟩,⟨(R u113 Z2507 113),Z6696,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3546,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1333,(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),Z1333,Z1333⟩,⟨(R u39 Z2003 39),Z6116,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2714 113),Z7091,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z495,Z3762,Z495,Z495⟩,⟨(R u93 Z1486 93),Z5240,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2199,Z6286,Z2199,Z2199⟩,⟨Z2982,Z7541,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z805 80),Z4756,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1735 u33 33),Z5548,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u109 Z2319 109),Z6542,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 (R u29 Z3115 29) 45),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z920 84),Z4811,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5665,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u109 Z2356 109),Z6586,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3357,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1158 24),(R (R Z4965 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1943,Z6003,Z1943,Z1943⟩,⟨(R u113 Z2552 113),Z6841,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,Z3616,Z354,Z354⟩,⟨Z1360,Z5063,Z1360,Z1360⟩,⟨(R Z2082 u120 120),Z6160,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2784 u120 120),Z7207,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z537 u12 12),Z3837,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1507 29),Z5422,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2235,Z6390,Z2235,Z2235⟩,⟨Z3006,Z7734,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3209,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z962 u17 17),(R (R Z4855 u56 56) u120 120),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1829,(R (R Z5757 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u45 Z2395 45),Z6630,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z268,Z3424,Z268,Z268⟩,⟨(R u24 (R Z1222 u20 20) 24),(R (R Z4988 u12 12) u76 76),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z1965,Z6046,Z1965,Z1965⟩,⟨(R u49 Z2589 49),Z6925,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u80 Z388 80),Z3672,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1411 u83 83),(R (R Z5144 u56 56) u120 120),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2150,Z6208,Z2150,Z2150⟩,⟨(R Z2839 u103 103),Z7390,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3875,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2265 u12 12),(R Z6430 u83 83),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3037,Z7800,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3297 128),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R (R Z5847 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u80 Z2468 80),Z6668,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z291,Z3491,Z291,Z291⟩,⟨Z1307,(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),Z1307,Z1307⟩,⟨(R u39 Z1987 39),Z6084,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2662,Z7039,Z2662,Z2662⟩⟩,⟨⟨Z459,Z3729,Z459,Z459⟩,⟨(R u84 Z1448 84),Z5208,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2180,Z6260,Z2180,Z2180⟩,⟨Z2956,Z7526,Z2956,Z2956⟩⟩,⟨⟨Z722,(R (R Z4739 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1594 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2297 45),Z6512,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3060⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3323,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1128,(R (R Z4930 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1867,Z5962,Z1867,Z1867⟩,⟨(R u113 Z2515 113),Z6723,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3564,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1342,(R (R Z5036 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u39 Z2034 39),Z6128,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2734,(R Z7100 u83 83),Z2734,Z2734⟩⟩,⟨⟨Z505,Z3767,Z505,Z505⟩,⟨(R u93 Z1490 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2211,Z6362,Z2211,Z2211⟩,⟨Z2986,Z7546,Z2986,Z2986⟩⟩,⟨⟨(R u80 Z812 80),Z4765,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1751,Z5574,Z1751,Z1751⟩,⟨(R u109 Z2323 109),Z6550,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 (R u93 Z3141 93) 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z924 84),Z4817,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5671,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u109 Z2362 109),Z6594,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3372,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R (R Z4970 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1948,Z6010,Z1948,Z1948⟩,⟨(R u113 Z2556 113),Z6856,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,Z3632,Z360,Z360⟩,⟨Z1374,Z5093,Z1374,Z1374⟩,⟨(R Z2107 u33 33),Z6178,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u39 Z2801 39),(R Z7307 u83 83),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z554,Z3850,Z554,Z554⟩,⟨(R u93 Z1527 93),Z5436,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2239,(R Z6408 u83 83),Z2239,Z2239⟩,⟨Z3018,Z7744,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3235 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1035 84),(R (R Z4872 u56 56) u120 120),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1833,(R (R Z5784 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u109 Z2409 109),Z6638,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z276,Z3452,Z276,Z276⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R Z4992 u12 12) u76 76),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨Z1969,Z6058,Z1969,Z1969⟩,⟨(R u113 Z2603 113),Z6984,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3684,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1417,Z5158,Z1417,Z1417⟩,⟨Z2156,Z6218,Z2156,Z2156⟩,⟨(R u49 Z2908 49),(R Z7495 u83 83),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3879,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5503 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2271,(R Z6438 u83 83),Z2271,Z2271⟩,⟨Z3043,Z7810,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 Z3306 128),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,(R (R Z4915 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1855,Z5851,Z1855,Z1855⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6680,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z295,Z3498,Z295,Z295⟩,⟨Z1321,(R (R Z5012 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u39 Z1994 39),Z6092,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u84 Z2669 84),Z7061,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z476,Z3737,Z476,Z476⟩,⟨(R u84 Z1457 84),(R (R Z5218 u56 56) u120 120),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2185,Z6268,Z2185,Z2185⟩,⟨Z2964,Z7532,Z2964,Z2964⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4744 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5533,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2303 45),Z6520,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3067⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3327,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1142 u88 88),(R (R Z4936 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨(R u49 Z2524 49),Z6756,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z331,Z3581,Z331,Z331⟩,⟨Z1347,(R (R Z5041 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2045,Z6136,Z2045,Z2045⟩,⟨Z2754,Z7130,Z2754,Z2754⟩⟩,⟨⟨(R Z509 u76 76),Z3793,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1494 93),Z5283,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2220,Z6367,Z2220,Z2220⟩,⟨Z2990,Z7559,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z819 80),Z4773,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1756,Z5585,Z1756,Z1756⟩,⟨(R u109 Z2328 109),Z6558,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3158,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z928,Z4827,Z928,Z928⟩,⟨Z1821,Z5696,Z1821,Z1821⟩,⟨Z2381,Z6606,Z2381,Z2381⟩⟩,⟨⟨Z249,Z3385,Z249,Z249⟩,⟨(R (R Z1197 u83 83) u88 88),(R (R Z4976 u12 12) u76 76),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z1954,Z6018,Z1954,Z1954⟩,⟨Z2575,Z6863,Z2575,Z2575⟩⟩,⟨⟨(R u24 Z369 24),Z3639,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1382,Z5108,Z1382,Z1382⟩,⟨(R u109 Z2121 109),Z6192,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2809 u56 56),Z7313,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z558,Z3856,Z558,Z558⟩,⟨(R u93 Z1532 93),Z5452,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2243,(R Z6416 u83 83),Z2243,Z2243⟩,⟨Z3028,Z7770,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3246 128),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R Z1039 u83 83) 84),(R (R Z4898 u56 56) u120 120),(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,⟨Z1837,Z5788,Z1837,Z1837⟩,⟨Z2435,Z6648,Z2435,Z2435⟩⟩,⟨⟨Z283,Z3458,Z283,Z283⟩,⟨(R Z1278 u17 17),(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1974,Z6068,Z1974,Z1974⟩,⟨(R u113 Z2615 113),Z7009,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3707,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5176,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2170,Z6228,Z2170,Z2170⟩,⟨(R u113 Z2928 113),Z7513,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z689,Z3884,Z689,Z689⟩,⟨(R u93 Z1580 93),Z5510,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2279,Z6494,Z2279,Z2279⟩,⟨Z3047,Z7835,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3313 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R (R Z4920 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1859,Z5883,Z1859,Z1859⟩,⟨(R u49 Z2492 49),Z6684,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z299,Z3505,Z299,Z299⟩,⟨Z1328,(R (R Z5018 u12 12) u76 76),Z1328,Z1328⟩,⟨(R u39 Z1999 39),Z6108,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2681,Z7086,Z2681,Z2681⟩⟩,⟨⟨(R Z483 u12 12),Z3758,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1476 29),Z5224,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2189,Z6276,Z2189,Z2189⟩,⟨Z2975,Z7536,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4748 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨(R u109 Z2315 109),Z6534,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3335,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1146,(R (R Z4955 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z5990,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2528 49),Z6798,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z3589,Z343,Z343⟩,⟨Z1351,(R (R Z5046 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2069,Z6144,Z2069,Z2069⟩,⟨Z2770,Z7146,Z2770,Z2770⟩⟩,⟨⟨Z524,Z3799,Z524,Z524⟩,⟨(R u93 Z1498 93),Z5297,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2224,Z6374,Z2224,Z2224⟩,⟨Z2994,(R Z7609 u83 83),Z2994,Z2994⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4780 u56 56) u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1762 u97 97),Z5599,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u45 Z2332 45),Z6570,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3098,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z905 u17 17) u20 20),Z4803,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1799,Z5651,Z1799,Z1799⟩,⟨(R u45 Z2337 45),Z6580,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3352,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1153 24),(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1936,Z6000,Z1936,Z1936⟩,⟨(R u113 Z2549 113),Z6832,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3613,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1357,(R (R Z5054 u12 12) u76 76),Z1357,Z1357⟩,⟨(R (R Z2079 u103 103) u120 120),Z6154,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z2781 u120 120),Z7165,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z533 u12 12),Z3823,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1504 29),Z5312,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2232,Z6384,Z2232,Z2232⟩,⟨Z2999,Z7710,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3195 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z958 u17 17) u20 20),Z4847,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1826,(R (R Z5747 u56 56) u120 120),Z1826,Z1826⟩,⟨(R u45 Z2386 45),Z6616,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z262,Z3413,Z262,Z262⟩,⟨(R u24 Z1204 24),(R (R Z4982 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1962,Z6034,Z1962,Z1962⟩,⟨(R u49 Z2586 49),Z6909,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z383,Z3647,Z383,Z383⟩,⟨(R Z1408 u83 83),Z5135,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2145,Z6202,Z2145,Z2145⟩,⟨(R (R Z2836 u103 103) u120 120),Z7354,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z563 u76 76),Z3868,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1553,Z5472,Z1553,Z1553⟩,⟨Z2253,(R Z6424 u83 83),Z2253,Z2253⟩,⟨Z3033,Z7789,Z3033,Z3033⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3293 128),Z88,Z88⟩,⟨(R Z1065 u17 17),(R (R Z4906 u12 12) u76 76),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1848,(R (R Z5811 u56 56) u120 120),Z1848,Z1848⟩,⟨(R (R Z2459 u16 16) u64 64),Z6662,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z288,Z3465,Z288,Z288⟩,⟨(R u93 Z1293 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1983 39),Z6078,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2652 u20 20),Z7017,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z446 65),Z3719,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1443,Z5190,Z1443,Z1443⟩,⟨Z2177,Z6254,Z2177,Z2177⟩,⟨Z2946,Z7523,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4736 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),Z5525,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2292 u76 76),Z6504,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3318,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1111 24),(R (R Z4926 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1864,Z5956,Z1864,Z1864⟩,⟨(R u113 Z2508 113),Z6702,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z314,Z3547,Z314,Z314⟩,⟨Z1335,(R (R Z5026 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2030,(R Z6118 u83 83),Z2030,Z2030⟩,⟨(R u113 Z2719 113),Z7092,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,Z3763,Z502,Z502⟩,⟨(R u93 Z1487 93),Z5244,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2204,Z6288,Z2204,Z2204⟩,⟨Z2983,Z7542,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z806 80),Z4757,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1736 u33 33),(R (R Z5555 u56 56) u120 120),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u109 Z2320 109),Z6544,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3121 29) 45),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z921 84),Z4812,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5668 u56 56) u120 120),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u109 Z2357 109),Z6588,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z218,Z3359,Z218,Z218⟩,⟨Z1160,(R (R Z4966 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1945,Z6004,Z1945,Z1945⟩,⟨(R u113 Z2553 113),Z6842,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3618,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1368,Z5066,Z1368,Z1368⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨Z2785,Z7240,Z2785,Z2785⟩⟩,⟨⟨Z538,Z3843,Z538,Z538⟩,⟨(R u29 Z1508 29),Z5425,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2236,Z6392,Z2236,Z2236⟩,⟨Z3009,Z7735,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3211,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1029 84),Z4862,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1830,(R (R Z5770 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6632,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z269,Z3427,Z269,Z269⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R Z4989 u12 12) u76 76),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z1966,Z6048,Z1966,Z1966⟩,⟨(R u49 Z2590 49),Z6950,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3675,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1412 u83 83),Z5148,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2151,Z6210,Z2151,Z2151⟩,⟨Z2893,(R Z7492 u83 83),Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3876,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),Z5478,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2266 u12 12),(R Z6432 u83 83),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3038,Z7801,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 Z3300 128),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R (R Z5848 u56 56) u120 120),Z1852,Z1852⟩,⟨(R u80 Z2476 80),Z6674,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z292,Z3493,Z292,Z292⟩,⟨Z1310,(R (R Z5009 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u39 Z1989 39),Z6086,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u84 Z2663 84),Z7045,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z465,Z3732,Z465,Z465⟩,⟨(R u84 Z1450 84),Z5211,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2182,Z6262,Z2182,Z2182⟩,⟨Z2958,Z7528,Z2958,Z2958⟩⟩,⟨⟨Z724,(R (R Z4740 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1595 93),Z5529,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2298 45),Z6514,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3061⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3324,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1131,(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),Z1131,Z1131⟩,⟨Z1868,Z5964,Z1868,Z1868⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6724,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z321,Z3566,Z321,Z321⟩,⟨Z1343,(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),Z1343,Z1343⟩,⟨(R u39 Z2035 39),Z6130,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2742,Z7120,Z2742,Z2742⟩⟩,⟨⟨(R Z506 u76 76),Z3769,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1491 93),Z5270,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2212,Z6364,Z2212,Z2212⟩,⟨Z2987,Z7547,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z813 80),Z4767,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1753,(R (R Z5577 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u109 Z2324 109),Z6552,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 (R u93 Z3147 93) 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z925 84),Z4820,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1818,(R (R Z5689 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u109 Z2363 109),Z6596,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3373,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,(R (R Z4972 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1950,Z6012,Z1950,Z1950⟩,⟨(R u113 Z2557 113),Z6857,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3633,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1376,(R (R Z5098 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u109 Z2110 109),Z6180,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u39 Z2803 39),Z7310,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z555,Z3852,Z555,Z555⟩,⟨(R u93 Z1528 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2240,(R Z6410 u83 83),Z2240,Z2240⟩,⟨Z3021,Z7748,Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3237,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 (R Z1036 u83 83) 84) u88 88),Z4887,(R (R u84 (R Z1036 u83 83) 84) u88 88),(R (R u84 (R Z1036 u83 83) 84) u88 88)⟩,⟨Z1834,(R (R Z5785 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u109 Z2420 109),Z6640,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z277,Z3454,Z277,Z277⟩,⟨Z1254,(R (R Z4993 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1971,Z6062,Z1971,Z1971⟩,⟨(R u113 Z2604 113),Z6985,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3691,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1420,Z5163,Z1420,Z1420⟩,⟨Z2159,Z6220,Z2159,Z2159⟩,⟨Z2916,(R Z7497 u83 83),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3880,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z5506,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2273,(R Z6440 u83 83),Z2273,Z2273⟩,⟨Z3044,Z7812,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u128 Z3309 128),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1096 24),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1856,Z5852,Z1856,Z1856⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6681,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z296,Z3500,Z296,Z296⟩,⟨Z1322,(R (R Z5014 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u39 Z1995 39),Z6094,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u84 Z2670 84),(R Z7082 u83 83),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z478,Z3738,Z478,Z478⟩,⟨(R Z1462 u76 76),Z5219,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2186,Z6270,Z2186,Z2186⟩,⟨Z2965,Z7533,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4745 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5535,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2312 45),Z6524,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3068⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3328,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1143 u88 88),(R (R Z4952 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5978 u83 83),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2525 49),(R Z6766 u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z332,Z3582,Z332,Z332⟩,⟨Z1348,(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),Z1348,Z1348⟩,⟨Z2048,Z6138,Z2048,Z2048⟩,⟨(R Z2757 u56 56),Z7137,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z510,Z3794,Z510,Z510⟩,⟨(R u93 Z1495 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2221,Z6368,Z2221,Z2221⟩,⟨Z2991,(R Z7599 u83 83),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z823 80),Z4774,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1759 u97 97),Z5588,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2329,Z6560,Z2329,Z2329⟩,(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3179 u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z929,Z4828,Z929,Z929⟩,⟨Z1822,(R (R Z5702 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2382,Z6608,Z2382,Z2382⟩⟩,⟨⟨Z255,Z3388,Z255,Z255⟩,⟨(R Z1198 u88 88),(R (R Z4977 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1956,Z6020,Z1956,Z1956⟩,⟨(R u49 Z2576 49),Z6876,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3641,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1383,(R (R Z5111 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z6194,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2828,Z7314,Z2828,Z2828⟩⟩,⟨⟨(R Z559 u76 76),Z3857,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1533 93),Z5453,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2245,(R Z6418 u83 83),Z2245,Z2245⟩,⟨Z3029,Z7772,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3254,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 (R Z1040 u83 83) 84) u88 88),(R (R Z4900 u56 56) u120 120),(R (R u84 (R Z1040 u83 83) 84) u88 88),(R (R u84 (R Z1040 u83 83) 84) u88 88)⟩,⟨Z1838,(R (R Z5798 u56 56) u120 120),Z1838,Z1838⟩,⟨Z2446,Z6654,Z2446,Z2446⟩⟩,⟨⟨Z284,Z3460,Z284,Z284⟩,⟨(R u93 Z1281 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z6070,Z1975,Z1975⟩,⟨(R Z2626 u83 83),Z7011,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨Z429,Z3708,Z429,Z429⟩,⟨(R (R Z1438 u12 12) u20 20),Z5177,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2171,Z6240,Z2171,Z2171⟩,⟨(R u113 Z2933 113),Z7514,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z693 u16 16),Z3885,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2280,Z6496,Z2280,Z2280⟩,⟨Z3048,Z7844,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 (R Z3314 u120 120) 128),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R (R Z4922 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1860,Z5935,Z1860,Z1860⟩,⟨(R u49 Z2499 49),Z6690,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z300,Z3506,Z300,Z300⟩,⟨Z1329,(R (R Z5020 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u39 Z2000 39),Z6113,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u49 Z2682 49),Z7087,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3759,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u29 Z1483 29),Z5228,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2191,Z6278,Z2191,Z2191⟩,⟨Z2976,Z7537,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4749 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1723,Z5544,Z1723,Z1723⟩,⟨(R u109 Z2316 109),Z6536,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3337,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1147 u88 88),(R (R Z4956 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1917 109),Z5992,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2529 49),(R Z6809 u83 83),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z347,Z3591,Z347,Z347⟩,⟨Z1353,(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),Z1353,Z1353⟩,⟨Z2071,Z6146,Z2071,Z2071⟩,⟨Z2777,Z7149,Z2777,Z2777⟩⟩,⟨⟨Z525,Z3800,Z525,Z525⟩,⟨(R u93 Z1499 93),Z5302,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2225,Z6376,Z2225,Z2225⟩,⟨Z2995,(R Z7625 u83 83),Z2995,Z2995⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4781,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R Z1763 u97 97),Z5607,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u45 Z2333 45),Z6572,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3094⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p47004 ok47004)
