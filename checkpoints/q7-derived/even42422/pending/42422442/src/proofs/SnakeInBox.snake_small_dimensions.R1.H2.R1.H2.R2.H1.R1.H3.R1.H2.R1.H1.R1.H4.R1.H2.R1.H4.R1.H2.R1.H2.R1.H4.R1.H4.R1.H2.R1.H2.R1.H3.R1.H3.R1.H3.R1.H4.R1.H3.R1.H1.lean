import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s36564 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3482023) (lf 8560117990604973473806) (lf 286725)) (node (lf 59926403915789) (lf 1116979577059786768) (lf 59926403915789) (lf 59926403915789)) (node (lf 127007083520135) (lf 100067235512366) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040960209) (lf 792724804284579878) (lf 16040960209) (lf 16040960209))) (node (node (lf 80396297311661228071944203) (lf 1144000075715338268) (lf 127554355527716) (lf 80396297311661228071944203)) (node (lf 105564995961004) (lf 6346391615862070296604) (lf 105564995961004) (lf 105564995961004)) (node (lf 8929188018558074372242) (lf 105565330604086) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775308983) (lf 936857584546742342) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295408773) (lf 1135002771931029550) (lf 7674737355146901635140) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 9371909845535072895004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 136354475212896) (lf 8389369941) (lf 8389369941)) (node (lf 8523817057) (lf 8560027915313891016712) (lf 8523817057) (lf 8523817057))) (node (node (lf 303139) (lf 14227767331) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 9298167906335885885470) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 10403020812) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 91268860657676) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 89620801110032) (lf 108861583835156) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 11677319184) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 116559910174766) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577896691) (lf 1130534359494672422) (lf 16577896691) (lf 16577896691))) (node (node (lf 94567463469188) (lf 10603749406) (lf 101166210285606) (lf 94567463469188)) (node (lf 64324987412517) (lf 9150359765465805717532) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098995421161226388) (lf 9298167919530025418806) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528440393833) (lf 1107999867945271376) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429905047) (lf 1116999922052169780) (lf 130855172161606) (lf 14429905047)) (node (lf 136901614297269) (lf 9150359766565317345310) (lf 136901614297269) (lf 136901614297269)) (node (lf 8523604055) (lf 9372062999808240975958) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 9002803816279254106120) (lf 3482023) (lf 3482023))) (node (node (lf 8412526040113556504708) (lf 17047249022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 7084360466799689891884) (lf 8523341871) (lf 8523341871)) (node (lf 16040911047) (lf 1130504671069667342) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 8560172032700990390284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 116559171977232) (lf 114359276273686) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 12214255632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044945627757707400) (lf 9371954891426951331886) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905641320661) (lf 1130534360165761072) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9346855575561) (lf 878297596391964716) (lf 9003056034351061729318) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 7896017197248293535772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951430) (lf 8265105220901695832128) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 1099005862830047336) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 253979) (lf 1144014371850010678) (lf 253979) (lf 253979)) (node (lf 94905178124558540946620442) (lf 8264952079822667284510) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942181) (lf 1130494775062216712) (lf 942181) (lf 942181)) (node (lf 3211543) (lf 129751499767816) (lf 3211543) (lf 3211543))) (node (node (lf 2617548809) (lf 1117015865977405536) (lf 2617548809) (lf 2617548809)) (node (lf 12953575609) (lf 9298023798844391161900) (lf 12953575609) (lf 12953575609)) (node (lf 16040960235) (lf 936833944576983060) (lf 16040960235) (lf 16040960235)) (node (lf 3391829) (lf 9076842996352382992396) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208351879) (lf 878288799225069596) (lf 8707655926492527198244) (lf 11208351879)) (node (lf 1450033) (lf 14227767312) (lf 1450033) (lf 1450033)) (node (lf 12322920488879407054862) (lf 9298059832039456702516) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9150688575524852891828) (lf 1130538758749208632) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12013707411) (lf 1144008871808360492) (lf 134152230699056) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 9371810766343270563868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056413) (lf 9371900862525073948744) (lf 2056413) (lf 2056413)) (node (lf 1139548161054572732) (lf 8559919828922833928200) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10551816850382935736334) (lf 1135012670153392192) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150015983770) (lf 9371810767442782191646) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 1130537656016338952) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 81373255860236) (lf 3162407) (lf 3162407))) (node (node (lf 7046832137) (lf 783712100156669968) (lf 7046832137) (lf 7046832137)) (node (lf 11953868501719538221060) (lf 8265105209906579554348) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16980484269) (lf 1130494776941264932) (lf 16980484269) (lf 16980484269)) (node (lf 3490145) (lf 7674593210272011567118) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 108861181181966) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 810742494416699408) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035937878814244998) (lf 9150404811357684154414) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040730801) (lf 1130511269750145062) (lf 16040730801) (lf 16040730801))) (node (node (lf 11476787339) (lf 783715955963707422) (lf 8707908128071660404772) (lf 11476787339)) (node (lf 3691405331) (lf 7084261378811794538524) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262509879364) (lf 9371810780636921724982) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310323415) (lf 1044943973456347206) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1237015) (lf 819754099167117364) (lf 8707800059272789360708) (lf 1237015)) (node (lf 35737953558581) (lf 9298275991627431346204) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 139654620758136) (lf 16980386013) (lf 16980386013)) (node (lf 8389599297) (lf 6789149491433807593480) (lf 8389599297) (lf 8389599297))) (node (node (lf 1400995) (lf 14362001475) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 9372080983420424912926) (lf 16980091053) (lf 16980091053)) (node (lf 7449944167) (lf 1062934733606715404) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 7305703363693911605260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 95662008287248) (lf 130851816718356) (lf 4630585349)) (node (lf 1433647) (lf 1116988373152940048) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 138550143057966) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577880243) (lf 1130504673351368752) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973579) (lf 963877533244899358) (lf 9076626837863919976486) (lf 1140973579)) (node (lf 64324987297813) (lf 6715398554930970476572) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 9372080996614564446262) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440295481) (lf 15838961772) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237141) (lf 1144013269854871604) (lf 129756331606096) (lf 1237141)) (node (lf 12953526453) (lf 7084333437505344225310) (lf 12953526453) (lf 12953526453)) (node (lf 8523603999) (lf 9372081019704308629600) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 101164197019656) (lf 3211529) (lf 3211529))) (node (node (lf 30239724199943) (lf 1117009263874179139) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575583) (lf 9297969755648862617644) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 10403037198) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 8707754992490189996044) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 123156241842192) (lf 134150485868566) (lf 1543577607)) (node (lf 131403519221927) (lf 1135007169977434128) (lf 131403519221927) (lf 131403519221927)) (node (lf 128656485138570) (lf 100067638165556) (lf 128656485138570) (lf 128656485138570)) (node (lf 139104933028069) (lf 891813891691561016) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44531361898505) (lf 900827139401121836) (lf 8560118009296671146032) (lf 44531361898505)) (node (lf 9002857884217955877012) (lf 9371756723147742019612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 9298167925027583557696) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040507) (lf 1099009161364930670) (lf 1040507) (lf 1040507))) (node (node (lf 1269907) (lf 13087801408) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 7084369466302363254814) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 1130511267736879112) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 8707908112678497615880) (lf 3391773) (lf 3391773))) (node (node (lf 7046832167) (lf 1144037461594194016) (lf 7046832167) (lf 7046832167)) (node (lf 12953526449) (lf 8265042159511796252716) (lf 12953526449) (lf 12953526449)) (node (lf 16040943787) (lf 1130531059751780372) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 7674521152677973508110) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13356032135) (lf 810737553593761820) (lf 7305739405685070168100) (lf 13356032135)) (node (lf 4362477615) (lf 16912449552) (lf 4362477615) (lf 4362477615)) (node (lf 6510223433) (lf 123157382692916) (lf 6510223433) (lf 6510223433)) (node (lf 69827109511255) (lf 936856485035114564) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1220629) (lf 819750794189783086) (lf 107764488110136) (lf 1220629)) (node (lf 135802505339063) (lf 116558702215196) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056415) (lf 9298276015816687157320) (lf 2056415) (lf 2056415)) (node (lf 8523800687) (lf 6124958618387998687240) (lf 8523800687) (lf 8523800687))) (node (node (lf 10671546511) (lf 1144021520621748288) (lf 10671546511) (lf 10671546511)) (node (lf 4362575901) (lf 116558836432926) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 738675560435449868) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 6125057699778824273932) (lf 3457325) (lf 3457325))) (node (node (lf 11745468587) (lf 1116978477548142608) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 9150593961442522431532) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960495) (lf 882795697320525860) (lf 7449960495) (lf 7449960495)) (node (lf 3195235) (lf 8781397854696597929998) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 134149948997646) (lf 1204359)) (node (lf 95119232770189) (lf 954857684640038928) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453701) (lf 7822284274044454305838) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638077617) (lf 936839992360697894) (lf 15638077617) (lf 15638077617))) (node (node (lf 24740957888523) (lf 810734798842003486) (lf 7231916401692590342182) (lf 24740957888523)) (node (lf 12148170899) (lf 9150296715071022415900) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 117659958689846) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372063017957968363734) (lf 1098987171132375110) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10671546515) (lf 12080930868) (lf 134153572876356) (lf 10671546515)) (node (lf 66524816023607) (lf 6641602572536254922782) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353181) (lf 9298167936022699835476) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 8707610875103090622472) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044026257412) (lf 16644333688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 95669054717996) (lf 4362592311) (lf 4362592311)) (node (lf 7449927719) (lf 738675560569667598) (lf 7449927719) (lf 7449927719)) (node (lf 3522875) (lf 8781442889593360089100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 100066497314832) (lf 8781397859094644441110) (lf 9463472261)) (node (lf 61026184060943) (lf 864790088797028368) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 9298113871936450363438) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727597867123) (lf 936845489918836784) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2080497675) (lf 1116999920575774750) (lf 108862791794726) (lf 2080497675)) (node (lf 101716973740197) (lf 7895990175650529263644) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248573974) (lf 117660629778496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121032761) (lf 16375832692) (lf 8121032761) (lf 8121032761))) (node (node (lf 12416376969) (lf 954863187500105782) (lf 129757942218856) (lf 12416376969)) (node (lf 1116998273120780468) (lf 7895990176750040891422) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17114587351) (lf 698134917183275016) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 107761266884616) (lf 3244301) (lf 3244301))) (node (node (lf 127005875298439) (lf 1144030864524427348) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325175) (lf 8264961094718503436332) (lf 17114325175) (lf 17114325175)) (node (lf 16712016103) (lf 1130531059349127182) (lf 16712016103) (lf 16712016103)) (node (lf 3293511) (lf 127552744914956) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617434119) (lf 136352529055760) (lf 91270471270436) (lf 2617434119)) (node (lf 105015105872015) (lf 1008911876090232848) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436399631) (lf 7379562419573154644020) (lf 5436399631) (lf 5436399631)) (node (lf 136905641205941) (lf 12349300792) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 44533509398541) (lf 954857689941966892) (lf 107763951239216) (lf 44533509398541)) (node (lf 31339772698647) (lf 9150404801462079504412) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 9372081002112122585152) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 5460866824533992112136) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 963875879145463872) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 9150404802561591132190) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 10402988040) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 6493893502061884063756) (lf 3522845) (lf 3522845))) (node (node (lf 3825606693) (lf 1135043458626453624) (lf 3825606693) (lf 3825606693)) (node (lf 614467) (lf 117659287601196) (lf 614467) (lf 614467)) (node (lf 1639378441399517284) (lf 891797948437413910) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359067) (lf 6125057700878335901710) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 10940022812) (lf 9002839860469435924516) (lf 9740205138888510980100)) (node (lf 3288702993) (lf 1135023662652096528) (lf 3288702993) (lf 3288702993)) (node (lf 1513262256791027728) (lf 8265096207105371308084) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 140204444672243) (lf 16845930564) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 46732801187861) (lf 11678277678) (lf 114361557975096) (lf 46732801187861)) (node (lf 135801968418983) (lf 138548935098396) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 123159530176596) (lf 1728667) (lf 1728667)) (node (lf 1148555360443678942) (lf 78074452492296) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12953313437) (lf 13423370312) (lf 12953313437) (lf 12953313437)) (node (lf 8389107765) (lf 138549069316126) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 792718755963994124) (lf 15906709733) (lf 15906709733)) (node (lf 3440943) (lf 90169349013516) (lf 3440943) (lf 3440943))) (node (node (lf 15772016811) (lf 783713199668314128) (lf 15772016811) (lf 15772016811)) (node (lf 1026930679425286276) (lf 9372062976718496792620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943791) (lf 11007123492) (lf 16040943791) (lf 16040943791)) (node (lf 3211625) (lf 7674638246268285353998) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 91269397528596) (lf 1335435)) (node (lf 103915728511117) (lf 1144008871808172048) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 9298023799943902789678) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857723101360) (lf 1130531060959739942) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 95118293049483) (lf 864780749256523806) (lf 8707655927592038826022) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 7084324429206577840156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 139650191573046) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372063017957162926262) (lf 16846028880) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12282224791) (lf 963869282075697204) (lf 8560226107782356140102) (lf 12282224791)) (node (lf 8120639541) (lf 94568603549726) (lf 8120639541) (lf 8120639541)) (node (lf 794719) (lf 9150593984532266614870) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 7305703361494888349704) (lf 3318163) (lf 3318163))) (node (node (lf 810742502000967812) (lf 16912449603) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309039) (lf 9150368781461153497132) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 1130494775464869902) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 101164465455116) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 109964249595920) (lf 9076590800270807924758) (lf 10000375941)) (node (lf 91276186993368266130636814) (lf 1116991671687872528) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035209) (lf 9298122879135705120814) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528305913909) (lf 1130531061630828592) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95667109314694) (lf 1144003926154002462) (lf 127554489745446) (lf 95667109314694)) (node (lf 101716973625493) (lf 9371729701549977747484) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 139650862661696) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641238713) (lf 1062977065811017832) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1515657) (lf 1008913531129298998) (lf 134156257230956) (lf 1515657)) (node (lf 516147) (lf 9371729702649489375262) (lf 516147) (lf 516147)) (node (lf 1585320401457348688) (lf 1130484879457419272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490065) (lf 114358336749576) (lf 3490065) (lf 3490065))) (node (node (lf 1035927981061849222) (lf 1135024762163740739) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9371810785588483047582) (lf 7822284272944942678060) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241481) (lf 1130537656418992142) (lf 15638241481) (lf 15638241481)) (node (lf 3457359) (lf 135249326424076) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134560903) (lf 139648916504592) (lf 6789194542823244169252) (lf 10134560903)) (node (lf 8781442908838841073806) (lf 13422362640) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7449665551) (lf 9150449850652492824628) (lf 7449665551) (lf 7449665551)) (node (lf 139104664330421) (lf 1062950677531951160) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10035389090457605750796) (lf 1116999921515298860) (lf 114361021104176) (lf 10035389090457605750796)) (node (lf 65424633159703) (lf 7822284264148849655836) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 136352864600136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 6789032397843495747592) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537312397) (lf 1008911876090257472) (lf 10537312397) (lf 10537312397)) (node (lf 2056371) (lf 7822284265248361283614) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 1062934733338279944) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 8559928838321111941132) (lf 3473695) (lf 3473695))) (node (node (lf 7046897701) (lf 1144052852273938499) (lf 7046897701) (lf 7046897701)) (node (lf 1663171) (lf 139649520484396) (lf 1663171) (lf 1663171)) (node (lf 15906726061) (lf 16845553686) (lf 15906726061) (lf 15906726061)) (node (lf 3318163) (lf 8560027918612425900046) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 1008913529384468508) (lf 8560181053094384680996) (lf 1138699)) (node (lf 106114751783085) (lf 1144037459110920208) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 9371954894725486215220) (lf 14430150867) (lf 14430150867)) (node (lf 140204444672215) (lf 1071964473856475204) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10537312389) (lf 1008901984982138926) (lf 130854232637496) (lf 10537312389)) (node (lf 135801968320663) (lf 9298113862040845713436) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 123159664394326) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 6125057697579801018376) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1581213) (lf 1135017065582231619) (lf 1581213) (lf 1581213)) (node (lf 12953559221) (lf 8265105202209998159902) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 882790748511567884) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 6494001588452941152268) (lf 3162419) (lf 3162419))) (node (node (lf 26941055131685) (lf 900806791724777488) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839069255) (lf 9150395804158429397038) (lf 5839069255) (lf 5839069255)) (node (lf 140203773485231) (lf 1130533259848810532) (lf 140203773485231) (lf 140203773485231)) (node (lf 3244397) (lf 7231952417295469838350) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 8707691943194918322190) (lf 77978150488493595035746308)) (node (lf 90671650296583557193433100) (lf 1134993975837704208) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023044231) (lf 7822239238048180518958) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960177) (lf 1130500274633703462) (lf 16040960177) (lf 16040960177))) (node (node (lf 9597722763) (lf 1144021518205829148) (lf 129753378816036) (lf 9597722763)) (node (lf 1466419) (lf 6420178592157042720796) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 8265006136212335362102) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310421719) (lf 13288824902) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14295670933) (lf 1135014320159031342) (lf 108864805060676) (lf 14295670933)) (node (lf 9076653869361651826838) (lf 9150593952646429409308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 138553498501216) (lf 6241820701) (lf 6241820701)) (node (lf 8523817025) (lf 8707601867903835865096) (lf 8523817025) (lf 8523817025))) (node (node (lf 319523) (lf 14228414548) (lf 319523) (lf 319523)) (node (lf 12685058205) (lf 9371954882630858309662) (lf 12685058205) (lf 12685058205)) (node (lf 15369543845) (lf 16845471756) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 8560036924712169029644) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 107212987154448) (lf 114359142055956) (lf 1089541)) (node (lf 8707709976289488486540) (lf 954858784151683088) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874249) (lf 117659421818926) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443662547) (lf 1130537658029604902) (lf 16443662547) (lf 16443662547))) (node (node (lf 94568470126730) (lf 13087522846) (lf 8560118003799113007142) (lf 94568470126730)) (node (lf 31339638464533) (lf 9297933718055750565916) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 9371954895824997842998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440393785) (lf 15570526312) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 118209782145171) (lf 1135006073083625524) (lf 134153707094086) (lf 118209782145171)) (node (lf 12953526455) (lf 9297933719155262193694) (lf 12953526455) (lf 12953526455)) (node (lf 6376054815) (lf 9372081014206750490710) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 7231952413996934955016) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 963886874261880899) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 98967589650476) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 1130511268139532302) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 8781532961585907662860) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 117658683621392) (lf 127553416003606) (lf 13221798021)) (node (lf 97318524510375) (lf 954863182198259728) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044949476249747592) (lf 9298276001523035996206) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905641320629) (lf 1130537658700693552) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 26939175854093) (lf 810742501865848876) (lf 9076897053841562697766) (lf 26939175854093)) (node (lf 9002857885867424759972) (lf 8264952078723155656732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 9150548936441364922432) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708339384) (lf 1130537662458789992) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 221195) (lf 900827140743299136) (lf 221195) (lf 221195)) (node (lf 1564861) (lf 9150395795362336374814) (lf 1564861) (lf 1564861)) (node (lf 827427) (lf 1130500272620437512) (lf 827427) (lf 827427)) (node (lf 3277079) (lf 130851011411976) (lf 3277079) (lf 3277079))) (node (node (lf 7046750245) (lf 1135030262339436640) (lf 7046750245) (lf 7046750245)) (node (lf 12953575601) (lf 9371810775139363586092) (lf 12953575601) (lf 12953575601)) (node (lf 15906726091) (lf 10403086356) (lf 15906726091) (lf 15906726091)) (node (lf 3424597) (lf 6124994650483552600078) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 774708756574732316) (lf 8781442902787499622436) (lf 13355835527)) (node (lf 3288719405) (lf 14362001424) (lf 3288719405) (lf 3288719405)) (node (lf 12322920488879407022094) (lf 9371846808334429126708) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 9298262528114529304756) (lf 891820488761327684) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14161191059) (lf 1144021519279570988) (lf 135251742343216) (lf 14161191059)) (node (lf 101717107957911) (lf 109961632350236) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810587) (lf 9150593976835685220424) (lf 1810587) (lf 1810587)) (node (lf 1139548160517701820) (lf 8781280757807751200776) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10551960965571011592206) (lf 1135012667535679552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 109961766567966) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 698136016963354636) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 8559955859918876213260) (lf 3309863) (lf 3309863))) (node (node (lf 7046897673) (lf 819740897712504848) (lf 7046897673) (lf 7046897673)) (node (lf 11953940559313576148996) (lf 9150548925446248644652) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127590573) (lf 792723704772952100) (lf 139104127590573) (lf 139104127590573)) (node (lf 3514795) (lf 91268994875406) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 114358739402766) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 819749693805658128) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 9297978763947629002798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709713) (lf 891803996086911014) (lf 15906709713) (lf 15906709713))) (node (node (lf 13624270987) (lf 783713201077731358) (lf 9003056033251550101540) (lf 13624270987)) (node (lf 7717969971) (lf 86871887822876) (lf 7717969971) (lf 7717969971)) (node (lf 12544200348022960848916) (lf 109963377180726) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204310323383) (lf 1130531063107223622) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47832447049751) (lf 819754092724666420) (lf 127556503011396) (lf 47832447049751)) (node (lf 3825655861) (lf 9372062967922403770396) (lf 3825655861) (lf 3825655861)) (node (lf 15101304989) (lf 139654889193596) (lf 15101304989) (lf 15101304989)) (node (lf 8389402689) (lf 7674593206973476683784) (lf 8389402689) (lf 8389402689))) (node (node (lf 1466531) (lf 15033720928) (lf 1466531) (lf 1466531)) (node (lf 16980091037) (lf 6641611587432091074604) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 1071941932861472780) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 7674638245168773726220) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 107214061027344) (lf 90170020102166) (lf 4630618117)) (node (lf 26941189349415) (lf 1135002771930857488) (lf 26941189349415) (lf 26941189349415)) (node (lf 110514274869385) (lf 139649654702126) (lf 110514274869385) (lf 110514274869385)) (node (lf 16309182643) (lf 1130511270421233712) (lf 16309182643) (lf 16309182643))) (node (node (lf 25840603766799) (lf 1008895937332641822) (lf 107763280150566) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 7084333436405832597532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248672326) (lf 109964048269376) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121131113) (lf 16846258284) (lf 8121131113) (lf 8121131113))) (node (node (lf 10134659209) (lf 864791194952532022) (lf 130855843250256) (lf 10134659209)) (node (lf 136902151184565) (lf 7379481342685233922078) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101321431) (lf 9372081032898448162936) (lf 15101321431) (lf 15101321431)) (node (lf 3227913) (lf 8560117987306438590472) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952352403462) (lf 1135023665269669972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114341567) (lf 9371756731943835041836) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 9530466318) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 114358605185036) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 123158389325840) (lf 135249997512726) (lf 2617319431)) (node (lf 131403519221903) (lf 1144014369366392848) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436432455) (lf 8264961099116549947444) (lf 5436432455) (lf 5436432455)) (node (lf 139104933028053) (lf 891813889544077368) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44533509398543) (lf 11544059948) (lf 8707691961886615994416) (lf 44533509398543)) (node (lf 9002857885867424645268) (lf 100066027552796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 9371954901322555981888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 1130537662861443182) (lf 2072827) (lf 2072827))) (node (node (lf 1269899) (lf 954868685058244672) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 100066161770526) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 891797947497889800) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 9003056017858387312648) (lf 3440925) (lf 3440925))) (node (node (lf 3825524745) (lf 1144037463741677664) (lf 3825524745) (lf 3825524745)) (node (lf 869299194305118384) (lf 9298059827641410191404) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9224444023324234301610) (lf 1071941933398343700) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424599) (lf 82472901722126) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 819744752848519196) (lf 101166076067876) (lf 7305658333200028598407)) (node (lf 3288719377) (lf 17046683664) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 136351522422836) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 1130517868833275972) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 29139004465171) (lf 864786796906020910) (lf 8560172056890246201400) (lf 29139004465171)) (node (lf 101717107859607) (lf 117658213859356) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826971) (lf 9372062992111659581512) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 6493893499862860808200) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12819095695) (lf 13422362659) (lf 12819095695) (lf 12819095695)) (node (lf 8389140541) (lf 117658348077086) (lf 8389140541) (lf 8389140541)) (node (lf 7315693637) (lf 1130493675819008012) (lf 7315693637) (lf 7315693637)) (node (lf 3506477) (lf 6493992581253686394892) (lf 3506477) (lf 3506477))) (node (node (lf 11611234443) (lf 1134992876326060048) (lf 11611234443) (lf 11611234443)) (node (lf 125907571875973) (lf 9298167914032467279916) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927727) (lf 891802896575283236) (lf 7449927727) (lf 7449927727)) (node (lf 3309923) (lf 9076545759876487626766) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 135249460641806) (lf 1335431)) (node (lf 130303739125901) (lf 1008900880973791248) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259987013) (lf 7896071250339426730030) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857723298000) (lf 11141341222) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 24740957921293) (lf 819744752982736926) (lf 7674638259462424887334) (lf 24740957921293)) (node (lf 16308936883) (lf 9297870667660967264284) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 123157516910646) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372063017957968363702) (lf 1130537660177088582) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12282159251) (lf 12080144436) (lf 135253084520516) (lf 12282159251)) (node (lf 8120639543) (lf 6715389548831227346974) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232471708) (lf 9371954912317672259668) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3219847) (lf 9002758780282980319240) (lf 3219847) (lf 3219847))) (node (node (lf 99517413499013) (lf 16643981379) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 7822203208151649861676) (lf 4362592303) (lf 4362592303)) (node (lf 7986798663) (lf 1130493675953225742) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 9002803818478277361676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 100060054863888) (lf 6789194535126662774806) (lf 10000343173)) (node (lf 25841409253391) (lf 12080021520) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035269) (lf 9371900848231422787630) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727329415253) (lf 11812429872) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3154370575) (lf 1134996726899245086) (lf 8560181054193896308774) (lf 3154370575)) (node (lf 134702591025331) (lf 8264925057125391384604) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038389123694614) (lf 123158187999296) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775554793) (lf 16846323828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220745) (lf 954863182198366262) (lf 134155988795496) (lf 1220745)) (node (lf 499763) (lf 8264925058224903012382) (lf 499763) (lf 499763)) (node (lf 14967038111) (lf 1130480481410842632) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 8707745983091911983112) (lf 3375377) (lf 3375377))) (node (node (lf 819750800901554310) (lf 1144030862041055299) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12819226783) (lf 9150404810258172526636) (lf 12819226783) (lf 12819226783)) (node (lf 15638257865) (lf 1062934733740933134) (lf 15638257865) (lf 15638257865)) (node (lf 3457353) (lf 129751768203276) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764917767) (lf 138549404860432) (lf 8560036937906308562980) (lf 4764917767)) (node (lf 131403384938639) (lf 1116998268757737488) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747471) (lf 105565196386356) (lf 7449747471) (lf 7449747471)) (node (lf 136905641074869) (lf 16845832248) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44533509398537) (lf 1008900885470511148) (lf 8707746005082144538672) (lf 44533509398537)) (node (lf 65424767508519) (lf 9297978754052024352796) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007711) (lf 116561655005256) (lf 1007711) (lf 1007711)) (node (lf 2072701) (lf 6051162634893771505672) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020038606868) (lf 963877535526600768) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056383) (lf 9297978755151535980574) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 16845438984) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 6789041407241773760524) (lf 3359007) (lf 3359007))) (node (node (lf 3288637449) (lf 1144050655733727352) (lf 3288637449) (lf 3288637449)) (node (lf 680003) (lf 123156845821996) (lf 680003) (lf 680003)) (node (lf 13429788191944845590572) (lf 1130512368188047382) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3391835) (lf 6493992582353198022670) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13490004103) (lf 10469531676) (lf 9076626836764408348708) (lf 13490004103)) (node (lf 35737416605713) (lf 1144030862041055248) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206729) (lf 8265105214304626065460) (lf 15101206729) (lf 15101206729)) (node (lf 136905775538391) (lf 1044942876092203076) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10182981059645083369476) (lf 13087653934) (lf 8560226100085774745656) (lf 10182981059645083369476)) (node (lf 135801968418967) (lf 139648446742556) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 136353669906516) (lf 2056395) (lf 2056395)) (node (lf 1148555360443678910) (lf 8559928836122088685576) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15100797085) (lf 963880284506996808) (lf 15100797085) (lf 15100797085)) (node (lf 4094009373) (lf 139648580960286) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 1130500272888872972) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 8560027917512914272268) (lf 3457327) (lf 3457327))) (node (node (lf 15771984011) (lf 810734797835190288) (lf 15771984011) (lf 15771984011)) (node (lf 8412670170696942895236) (lf 9372080991117006307372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114718439) (lf 1044925283906158628) (lf 17114718439) (lf 17114718439)) (node (lf 3228009) (lf 96766553096206) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 96766955749396) (lf 1597579)) (node (lf 130303739076749) (lf 819750793317302288) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 9371810776238875213870) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857454665904) (lf 1062940781927301158) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 95118293049477) (lf 864777994370547742) (lf 9002803832771928522790) (lf 95118293049477)) (node (lf 1482805) (lf 94568469331996) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 8265096208204882935862) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372058511608756486326) (lf 1044949473161969744) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14429708439) (lf 1008905283517022260) (lf 8707800060372300988486) (lf 14429708439)) (node (lf 8120705081) (lf 7822194193255813709854) (lf 8120705081) (lf 8120705081)) (node (lf 8523620447) (lf 9298167937122211463254) (lf 8523620447) (lf 8523620447)) (node (lf 3326211) (lf 7674638242969750470664) (lf 3326211) (lf 3326211))) (node (node (lf 1026919682631049378) (lf 16913031292) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309023) (lf 9297942734051098345516) (lf 4228309023) (lf 4228309023)) (node (lf 15638257863) (lf 792718756098211854) (lf 15638257863) (lf 15638257863)) (node (lf 3473729) (lf 8560117989505461846028) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 1335312) (lf 101165136543766) (lf 11074117765)) (node (lf 91277957943850287122169894) (lf 1135006070465789968) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044949476249747652) (lf 9371909855430677545006) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727329169461) (lf 1062946279485440048) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95668115988618) (lf 1144001175226966046) (lf 130853024677926) (lf 95668115988618)) (node (lf 134702591025317) (lf 6715425576528734748700) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 8265096213702441074752) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905708437736) (lf 1130533264412213352) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 101165137297544) (lf 1116992774085738550) (lf 135255768875116) (lf 101165137297544)) (node (lf 516139) (lf 7084360459103108497438) (lf 516139) (lf 516139)) (node (lf 15101321425) (lf 738675560167014408) (lf 15101321425) (lf 15101321425)) (node (lf 3522833) (lf 8560226073697495678984) (lf 3522833) (lf 3522833))) (node (node (lf 8486322024707295297670) (lf 1144031964036055126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 16712016073) (lf 1130494775867523092) (lf 16712016073) (lf 16712016073)) (node (lf 3539279) (lf 8707908114877520871436) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208302727) (lf 139646432993296) (lf 7305703376888051138596) (lf 11208302727)) (node (lf 8781505959783715651726) (lf 1008916274136809488) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879407054918) (lf 9298023803242437673012) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9298276040563618513108) (lf 1130533261190987832) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10035389090457605750792) (lf 1135001675037114412) (lf 127555160834096) (lf 10035389090457605750792)) (node (lf 93694038668630720082395158) (lf 8265006121918684200988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 138551887888456) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 7305541231908302716936) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14832345229) (lf 1008913531800387648) (lf 14832345229) (lf 14832345229)) (node (lf 1400987) (lf 8265006123018195828766) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 1130533257969762312) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 6051198665889813790732) (lf 3490079) (lf 3490079))) (node (node (lf 7046733833) (lf 1144052856904466556) (lf 7046733833) (lf 7046733833)) (node (lf 1728707) (lf 8265096202707324796972) (lf 1728707) (lf 1728707)) (node (lf 139104127639725) (lf 1044920335768289302) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375457) (lf 6494001589552452780046) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1006739467) (lf 1116982328255512604) (lf 8707755005684329529380) (lf 1006739467)) (node (lf 11879702701) (lf 1135043453861691408) (lf 11879702701) (lf 11879702701)) (node (lf 16309199059) (lf 9298276004821570879540) (lf 16309199059) (lf 16309199059)) (node (lf 140204444672183) (lf 1130534361507938372) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12147990677) (lf 1008913530592428078) (lf 134152767569976) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 9371900838335818137628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 136353804124246) (lf 6510321749) (lf 6510321749)) (node (lf 8523849849) (lf 6493992579054663139336) (lf 8523849849) (lf 8523849849))) (node (node (lf 1843357) (lf 1135017070347386952) (lf 1843357) (lf 1843357)) (node (lf 12953559213) (lf 9150548917749667250206) (lf 12953559213) (lf 12953559213)) (node (lf 15906676933) (lf 891797947766325260) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 6789149493632830849036) (lf 3391797) (lf 3391797))) (node (node (lf 26941055082509) (lf 10603446288) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 9297969756748374245422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773452463) (lf 1071946881670430756) (lf 140203773452463) (lf 140203773452463)) (node (lf 3309933) (lf 7305739393590442262542) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 9076626824669780443150) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 1144001175226662928) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575462789314) (lf 7896026214343152943150) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927441) (lf 828753601303609382) (lf 16040927441) (lf 16040927441))) (node (node (lf 11476770955) (lf 774708756708950046) (lf 134151425392676) (lf 11476770955)) (node (lf 3691421747) (lf 6641539521041959993372) (lf 3691421747) (lf 3691421747)) (node (lf 51132995510293) (lf 9150449851752004452406) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204310421687) (lf 16845946950) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117110136348821) (lf 1144009973803499566) (lf 114362363281476) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 9298167905236374257692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 139653010145376) (lf 8389369885) (lf 8389369885)) (node (lf 8523620417) (lf 9002749773083725561864) (lf 8523620417) (lf 8523620417))) (node (node (lf 1351843) (lf 14227767363) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 9298275992726942973982) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041038983332) (lf 1044920335097200652) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506487) (lf 9076545758776975998988) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 94568939094032) (lf 127553281785876) (lf 872488965)) (node (lf 8707709974640019669132) (lf 963865983540641808) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101532530700077006856) (lf 123156980039726) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16443662515) (lf 1130538757541249062) (lf 16443662515) (lf 16443662515))) (node (node (lf 94568470126724) (lf 954849988058832926) (lf 8707691956389057855526) (lf 94568470126724)) (node (lf 64325255864357) (lf 9371720694350722990108) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 9298276005921082507318) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147497) (lf 15570264168) (lf 8121147497) (lf 8121147497))) (node (node (lf 118209782210711) (lf 1135006070465912884) (lf 135253218738246) (lf 118209782210711)) (node (lf 136902151184567) (lf 9371720695450234617886) (lf 136902151184567) (lf 136902151184567)) (node (lf 1040479) (lf 9298276029010826690656) (lf 1040479) (lf 1040479)) (node (lf 3547567) (lf 7305739390291907379208) (lf 3547567) (lf 3547567))) (node (node (lf 3691372583) (lf 1008922875703066708) (lf 3691372583) (lf 3691372583)) (node (lf 12953575607) (lf 8264952087519248678956) (lf 12953575607) (lf 12953575607)) (node (lf 16577781959) (lf 1130512367651176462) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 108861046964236) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 117653516083216) (lf 129752439291926) (lf 7231862348606289805445)) (node (lf 105015240155303) (lf 1008906378532012048) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044949476249731208) (lf 9372062977818008420398) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104664576213) (lf 1130538758212337712) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361898509) (lf 819749701120606252) (lf 7674674293757002055728) (lf 44531361898509)) (node (lf 9002857885867424759956) (lf 9150395794262824747036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 9371909865326282195008) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905574121656) (lf 1130538761970434152) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1286299) (lf 12886237248) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 9297969747952281223198) (lf 1548467) (lf 1548467)) (node (lf 843811) (lf 828747552714588168) (lf 843811) (lf 843811)) (node (lf 3293463) (lf 134149546344456) (lf 3293463) (lf 3293463))) (node (node (lf 3825606695) (lf 1135030259721961539) (lf 3825606695) (lf 3825606695)) (node (lf 12953559225) (lf 109962706092076) (lf 12953559225) (lf 12953559225)) (node (lf 15906726059) (lf 16845537300) (lf 15906726059) (lf 15906726059)) (node (lf 3539285) (lf 6493929531958414721038) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208417415) (lf 783715955829489692) (lf 9002803831672416895012) (lf 11208417415)) (node (lf 35737416622125) (lf 15033171984) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920488879004368910) (lf 116560312827956) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 9298276040562678857908) (lf 891820486613844036) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12013723795) (lf 810743601377476654) (lf 9003056039848619868208) (lf 12013723795)) (node (lf 135802102669491) (lf 8265042150715703230492) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827027) (lf 9298167929425630068808) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 9076428662987640897544) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777399830) (lf 1144019869408149568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 8265042151815214858270) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 1130481581190922252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375405) (lf 7674521151578461880332) (lf 3375405) (lf 3375405))) (node (node (lf 1400875) (lf 864776894657298448) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 9298122878036193493036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135037413930598572) (lf 1130500274499485732) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3539297) (lf 8560036925811680657422) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 127552879132686) (lf 1597573)) (node (lf 97318390292645) (lf 864785690750451728) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 9371765740242601426990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709681) (lf 891803993939427366) (lf 15906709681) (lf 15906709681))) (node (node (lf 7453250302387237781643) (lf 878297595452440606) (lf 9076897052742051069988) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 7895918118056491204636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879316) (lf 8265042165009354391606) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310192311) (lf 1130533262130511942) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256632915856606773254) (lf 864790095440904244) (lf 129755526299716) (lf 10256632915856606773254)) (node (lf 66524279136309) (lf 9372080982320913285148) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353237) (lf 9150548947436481200212) (lf 16980353237) (lf 16980353237)) (node (lf 8120967233) (lf 91268592222216) (lf 8120967233) (lf 8120967233))) (node (node (lf 1351717) (lf 15033172035) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 6715398563727063498796) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7047274535) (lf 1130538755796418572) (lf 7047274535) (lf 7047274535)) (node (lf 3473723) (lf 96766418878476) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 98966985670672) (lf 6494001593950499291158) (lf 4630683653)) (node (lf 26941189316623) (lf 1144009971319816208) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035271) (lf 8265096203806836424750) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224480056519836713138) (lf 891809493645049904) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080514063) (lf 1008913529518686238) (lf 8560172046994641551398) (lf 2080514063)) (node (lf 93091568025198314593337380) (lf 95667980976156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12617996332616565440534) (lf 8265042170506912530496) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121131065) (lf 15973179502) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237129) (lf 864791188510081078) (lf 134154378182736) (lf 1237129)) (node (lf 16711622837) (lf 95668115193886) (lf 16711622837) (lf 16711622837)) (node (lf 17114603743) (lf 108862054031430) (lf 17114603743) (lf 17114603743)) (node (lf 3358987) (lf 8707691939896383438856) (lf 3358987) (lf 3358987))) (node (node (lf 100617059360903) (lf 1135023662652096579) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 7084369473998944649260) (lf 12819292335) (lf 12819292335)) (node (lf 8121032777) (lf 16845488142) (lf 8121032777) (lf 8121032777)) (node (lf 3211591) (lf 8781587004781436207116) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 136350381572112) (lf 6494001601647080685604) (lf 4764803079)) (node (lf 96218744414351) (lf 12885426192) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747531) (lf 9150404814656219037748) (lf 7449747531) (lf 7449747531)) (node (lf 139104933028021) (lf 1130512370469748792) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 26939175837705) (lf 11543273516) (lf 9002839867066505691184) (lf 26939175837705)) (node (lf 1499191) (lf 7896026204447548293148) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 9298276011418640646208) (lf 761939) (lf 761939)) (node (lf 2089211) (lf 1130538762775740532) (lf 2089211) (lf 2089211))) (node (node (lf 1286173) (lf 954868679756505152) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 7896026205547059920926) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 1130512367248523272) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 6051171644292049518604) (lf 3473693) (lf 3473693))) (node (node (lf 7046897703) (lf 1135043456478969976) (lf 7046897703) (lf 7046897703)) (node (lf 565315) (lf 9371846803936382615596) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 1130494776001740822) (lf 1941613) (lf 1941613)) (node (lf 3490135) (lf 8781325797102559870990) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 864780749122306076) (lf 8560118002699601379364) (lf 1122313)) (node (lf 35737416622097) (lf 1008922871206674448) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510223377) (lf 138550545711156) (lf 6510223377) (lf 6510223377)) (node (lf 66528440148023) (lf 13154607172) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46731190509587) (lf 864786790463569966) (lf 108863999754296) (lf 46731190509587)) (node (lf 135802102669479) (lf 123155772080156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 9372081006510169096264) (lf 1728715) (lf 1728715)) (node (lf 140204310388959) (lf 6789041405042750504968) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8191210140077751713934) (lf 13423108168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 123155906297886) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 747682759690207244) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 6789140486433576091660) (lf 3359023) (lf 3359023))) (node (node (lf 15772000427) (lf 1144000075715018768) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276696404162) (lf 9371954890327439704108) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8523735087) (lf 891802894427799588) (lf 8523735087) (lf 8523735087)) (node (lf 3342691) (lf 6789194530728616263694) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 90169885884436) (lf 1597575)) (node (lf 97318390243469) (lf 1116987273641295888) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 8265006131814288850990) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857723297968) (lf 16845684774) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 9887652990688889487364) (lf 819741998096760862) (lf 96768163708966) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 9371657643955939688476) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 136351656640566) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372063017957968232630) (lf 1130538759688732742) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14429642899) (lf 13087703092) (lf 8707908145663846449220) (lf 14429642899)) (node (lf 4362543157) (lf 7084324430306089467934) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 9372062998708729348180) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 6789194527430081380360) (lf 3260675) (lf 3260675))) (node (node (lf 125906229502117) (lf 16644595832) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 7895990184446622285868) (lf 4362592287) (lf 4362592287)) (node (lf 6912794663) (lf 747682759824424974) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 7305739392490930634764) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 107214597963792) (lf 96767089967126) (lf 11074084997)) (node (lf 61026049810471) (lf 954862082686615568) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 8265105211006091182126) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727597867093) (lf 16845766704) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 783713206178758790) (lf 1134993975838007326) (lf 114360350015526) (lf 783713206178758790)) (node (lf 134702322573477) (lf 9150368772665060474908) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 136352327729216) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 16509788278) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1515669) (lf 963870381587324982) (lf 135255500439656) (lf 1515669)) (node (lf 499755) (lf 9150368773764572102686) (lf 499755) (lf 499755)) (node (lf 17114587295) (lf 698136016694919176) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 7674737322161552801800) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981531652258) (lf 1008923977362178134) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 17114325167) (lf 9297978762848117375020) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 1071941932995690510) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359055) (lf 130851279847436) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 138546787147792) (lf 8707610890496253411364) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 1135012667535654928) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5033746447) (lf 7822284277342989189172) (lf 5033746447) (lf 5033746447)) (node (lf 139104664461525) (lf 1044936279022436408) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035244958226898321416) (lf 1008913530458210348) (lf 108863462883376) (lf 10035244958226898321416)) (node (lf 65424767508503) (lf 9371765730346996776988) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 117661166649416) (lf 680011) (lf 680011)) (node (lf 8389566573) (lf 6124949611188743929864) (lf 8389566573) (lf 8389566573))) (node (node (lf 10478164998020038606860) (lf 1008911876090232867) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466539) (lf 9371765731446508404766) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 1044920334828765192) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 7674485122781442850828) (lf 3408159) (lf 3408159))) (node (node (lf 7046832165) (lf 1144050657881211000) (lf 7046832165) (lf 7046832165)) (node (lf 1614019) (lf 136350985551916) (lf 1614019) (lf 1614019)) (node (lf 1639370194860933164) (lf 936833944711200790) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3490139) (lf 6789140487533087719438) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13490004101) (lf 13087506460) (lf 107763145932836) (lf 13490004101)) (node (lf 4362477585) (lf 1117015860944044048) (lf 4362477585) (lf 4362477585)) (node (lf 15034097864) (lf 9150593965840568942644) (lf 15034097864) (lf 15034097864)) (node (lf 136905775538359) (lf 1130531062973005892) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10537312403) (lf 954858789453594670) (lf 127555697705016) (lf 10537312403)) (node (lf 105015642742935) (lf 8265096193911231774748) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 138552693194836) (lf 1663131) (lf 1663131)) (node (lf 1148555360443547838) (lf 81372987424776) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1581215) (lf 1008916280780783688) (lf 1581215) (lf 1581215)) (node (lf 8389107757) (lf 9150539910550412492830) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 828747552983023628) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 8781388846397831544844) (lf 3506479) (lf 3506479))) (node (node (lf 8633859947400709554314) (lf 819741997224149008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026937276495052932) (lf 98967723868206) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911023) (lf 1130531060825522212) (lf 16040911023) (lf 16040911023)) (node (lf 3309929) (lf 8560081961807954444302) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 101165002326036) (lf 1335443)) (node (lf 6936768500368374268044) (lf 864786790262095888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 109962840309806) (lf 57729796874309) (lf 57729796874309)) (node (lf 129757943038128) (lf 1130533259983028262) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 774704907278172292) (lf 900827138461597726) (lf 9076590809066900946982) (lf 774704907278172292)) (node (lf 31339638579237) (lf 7895981168451274506268) (lf 31339638579237) (lf 31339638579237)) (node (lf 990909030104334484) (lf 8265105215404137693238) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2039929) (lf 1071971070926241872) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 1008913530995081268) (lf 127556637229126) (lf 12282159239)) (node (lf 106115288719541) (lf 7895981169550786134046) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338079) (lf 9371954913417183887446) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 96766150443016) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 17046986878) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8523341879) (lf 9371729710346070769708) (lf 8523341879) (lf 8523341879)) (node (lf 15638257831) (lf 1130500273023090702) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 8781478918390379118604) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 548880) (lf 107762206408726) (lf 13221601413)) (node (lf 91277957880799342247591950) (lf 1144013269854748688) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 936859236700815496) (lf 9150593962542034059310) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 112434528969722038816768052) (lf 1130533260654116912) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 95668115988614) (lf 1144021518340046878) (lf 135251071254566) (lf 95668115988614)) (node (lf 134702859460773) (lf 7084360458003596869660) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 9150539929242110165056) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521933496) (lf 1071984265065775208) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269787) (lf 1135007172595253302) (lf 135256305746036) (lf 1269787)) (node (lf 1007679) (lf 98966650126366) (lf 1007679) (lf 1007679)) (node (lf 15101305041) (lf 1130493675550572552) (lf 15101305041) (lf 15101305041)) (node (lf 3195157) (lf 8707800026287440527368) (lf 3195157) (lf 3195157))) (node (node (lf 3288653861) (lf 1144031966183538774) (lf 3288653861) (lf 3288653861)) (node (lf 4362543153) (lf 8265006130714777223212) (lf 4362543153) (lf 4362543153)) (node (lf 1117020816129425608) (lf 891797948303196180) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244369) (lf 8781695091172493295628) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355786375) (lf 139651063988240) (lf 96768029491236) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 1135017065582231568) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322848423588385046542) (lf 109963242962996) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9298276040563618513076) (lf 1071957876786708536) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035389090457605734408) (lf 1135001672419401772) (lf 129754184122416) (lf 10035389090457605734408)) (node (lf 93696104730989123407855654) (lf 9150449837458353291292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 139651399532616) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703836) (lf 7674476113383164837896) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8117414155484147122316) (lf 1116998271643877440) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 9150449838557864919070) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 1071941932593037320) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 6493920523659648335884) (lf 3522847) (lf 3522847))) (node (node (lf 3825606665) (lf 711654505045000208) (lf 3825606665) (lf 3825606665)) (node (lf 1613893) (lf 9298113870836938735660) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 1071941933532561430) (lf 16980484325) (lf 16980484325)) (node (lf 3408225) (lf 6789149494732342476814) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2885787659) (lf 1116999920441557020) (lf 8781541981979301953572) (lf 2885787659)) (node (lf 12953460911) (lf 1144050653250650128) (lf 12953460911) (lf 12953460911)) (node (lf 16309215443) (lf 9372062981116543303732) (lf 16309215443) (lf 16309215443)) (node (lf 136905775440087) (lf 1130537660042870852) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14295474325) (lf 1116988376039227438) (lf 135252279214136) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 8265105201110486532124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 138552827412566) (lf 8389402717) (lf 8389402717)) (node (lf 8523849825) (lf 6789140484234552836104) (lf 8523849825) (lf 8523849825))) (node (node (lf 1843393) (lf 1144024267454660680) (lf 1843393) (lf 1843393)) (node (lf 12953559197) (lf 9371909846634584522782) (lf 12953559197) (lf 12953559197)) (node (lf 15906676901) (lf 1130512367516958732) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 7305658327697637818380) (lf 3424565) (lf 3424565))) (node (node (lf 59926672416805) (lf 954849988058529808) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 9371756733043346669614) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144045712696983726) (lf 1130534359360454692) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342701) (lf 7674674275065304383502) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 1138821) (lf 3449251) (lf 107761669537806) (lf 1138821)) (node (lf 90673421184014633310388236) (lf 783720896249823248) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 963880284776317062) (lf 8264961095818015064110) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927409) (lf 1130504672680280102) (lf 16040927409) (lf 16040927409))) (node (node (lf 13624254603) (lf 878296495940796446) (lf 135250937036836) (lf 13624254603)) (node (lf 7717953587) (lf 6715326497336932417564) (lf 7717953587) (lf 7717953587)) (node (lf 64327135043605) (lf 9298023804341949300790) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 1044943975603830854) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7822230220957683957892) (lf 1144009971319988270) (lf 8560226106682844512324) (lf 7822230220957683957892)) (node (lf 1515577) (lf 9371954881531346681884) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 138555109113976) (lf 15101305045) (lf 15101305045)) (node (lf 8389599329) (lf 6494001586253917896712) (lf 8389599329) (lf 8389599329))) (node (node (lf 1368227) (lf 14362632278) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 9372062969021915398174) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 1130531059214909452) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 6789194529629104635916) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 95668450738192) (lf 129752305074196) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 1008901980485435408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614661) (lf 136351119769646) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577880275) (lf 828759098861748272) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 963857187447791646) (lf 9002839861568947552294) (lf 1171471)) (node (lf 64325255864341) (lf 6641611578635998052380) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 9372062982216054931510) (lf 1761367) (lf 1761367)) (node (lf 8121147449) (lf 16846225512) (lf 8121147449) (lf 8121147449))) (node (node (lf 7896026205551422750854) (lf 1144013272338382900) (lf 127557308317776) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 6715398556030482104350) (lf 16711622839) (lf 16711622839)) (node (lf 778271) (lf 9372063005305799114848) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 7674674271766769500168) (lf 3178761) (lf 3178761))) (node (node (lf 3154436103) (lf 1117009266760155220) (lf 3154436103) (lf 3154436103)) (node (lf 12953575599) (lf 9150395803058917769260) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 936833944174329870) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 8560181039900245147660) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 117660831105040) (lf 130851950936086) (lf 1006706695)) (node (lf 97318524477583) (lf 1116992771199516688) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772246155) (lf 9372080992216517935150) (lf 15772246155) (lf 15772246155)) (node (lf 139104664576181) (lf 1130511270958104632) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 26939175854089) (lf 864785697394393132) (lf 101166881374256) (lf 26939175854089)) (node (lf 9002839869819446395028) (lf 9297969746852769595420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 9150593972437638709312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1024123) (lf 1130534364192292972) (lf 1024123) (lf 1024123))) (node (node (lf 1302683) (lf 12885450816) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 9371756724247253647390) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 1130504670667014152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 135249057988616) (lf 3375389) (lf 3375389))) (node (node (lf 3288653833) (lf 1135030264486920288) (lf 3288653833) (lf 3288653833)) (node (lf 12953559217) (lf 7896107278036934131756) (lf 12953559217) (lf 12953559217)) (node (lf 16040943819) (lf 1044920335634071572) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 6789077437138304417806) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 878297595318222876) (lf 9076590807967389319204) (lf 13355901063)) (node (lf 26941189365777) (lf 16643981328) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712209) (lf 117659824472116) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 1130512371275055172) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 7305793459875714990136) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 9371846795140289593372) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827019) (lf 9371954905720602493000) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 6051171642093026263048) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399822) (lf 1144019866924638272) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 9298059819944828796958) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 698139315498287116) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 82472767504396) (lf 3391789) (lf 3391789))) (node (node (lf 3154485291) (lf 10469212176) (lf 3154485291) (lf 3154485291)) (node (lf 125908377215173) (lf 9371909854331165917228) (lf 125908377215173) (lf 125908377215173)) (node (lf 1957999) (lf 828752501791981604) (lf 1957999) (lf 1957999)) (node (lf 3162467) (lf 8707610878401625505806) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 130851414065166) (lf 1138823)) (node (lf 97318390292621) (lf 11543085072) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 105564793733166) (lf 1646665) (lf 1646665)) (node (lf 15906513073) (lf 1130512369261789222) (lf 15906513073) (lf 15906513073))) (node (node (lf 1155085) (lf 810737553727979550) (lf 6789194543922755797030) (lf 1155085)) (node (lf 12282405043) (lf 8264852999531353325596) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 116560447045686) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805189939383) (lf 1130534361642156102) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10256777044238822162438) (lf 900827139937992756) (lf 130855037943876) (lf 10256777044238822162438)) (node (lf 4362543159) (lf 6420241643651337650206) (lf 4362543159) (lf 4362543159)) (node (lf 14832803997) (lf 9150593983432754987092) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 8560036922513145774088) (lf 3187075) (lf 3187075))) (node (node (lf 3557138469) (lf 15033983072) (lf 3557138469) (lf 3557138469)) (node (lf 1564735) (lf 7084333445201925619756) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 698139315632504846) (lf 7449927751) (lf 7449927751)) (node (lf 3506491) (lf 8560081960708442816524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 100059182293008) (lf 91269531746326) (lf 4630814725)) (node (lf 61026184060967) (lf 819754091852234768) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614601) (lf 9150539919346505515054) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007157) (lf 1130512369932877872) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 1116982328389730334) (lf 8707745999584586399782) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 7822203199355556839452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 116561118134336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 16846274670) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1515671) (lf 12215148598) (lf 135253889826896) (lf 1515671)) (node (lf 16711688377) (lf 7822203200455068467230) (lf 16711688377) (lf 16711688377)) (node (lf 15101321375) (lf 130852286586990) (lf 15101321375) (lf 15101321375)) (node (lf 3195149) (lf 7674728314962298044424) (lf 3195149) (lf 3195149))) (node (node (lf 127005875364007) (lf 1135023667417153620) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 100067101294636) (lf 12819292319) (lf 12819292319)) (node (lf 13282196222757368004680) (lf 1044920335231418382) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260743) (lf 9076734909961325903884) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1543626759) (lf 136347495456784) (lf 6789149506826970382372) (lf 1543626759)) (node (lf 131403384971431) (lf 954868679756480528) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449747527) (lf 9297978767246163886132) (lf 7449747527) (lf 7449747527)) (node (lf 136905641205973) (lf 936849887965347896) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44531361882121) (lf 13087637548) (lf 9076626843361478115376) (lf 44531361882121)) (node (lf 31339772796967) (lf 8264961085922410414108) (lf 31339772796967) (lf 31339772796967)) (node (lf 761931) (lf 9372062987713613070400) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 5239505895649074839560) (lf 2056435) (lf 2056435))) (node (node (lf 33537050976269) (lf 963875884313002048) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564843) (lf 8264961087021922041886) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 936833943771676680) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 6124958620587021942796) (lf 3490077) (lf 3490077))) (node (node (lf 7046750217) (lf 1135043453861691459) (lf 7046750217) (lf 7046750217)) (node (lf 581699) (lf 116559775957036) (lf 581699) (lf 581699)) (node (lf 68726792429613) (lf 1130504671606538262) (lf 68726792429613) (lf 68726792429613)) (node (lf 3539287) (lf 9076473702282449567758) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4899086345) (lf 900827138327379996) (lf 8707691955289546227748) (lf 4899086345)) (node (lf 4362477613) (lf 1117009263874179088) (lf 4362477613) (lf 4362477613)) (node (lf 53331750363153) (lf 139650057355316) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975031351) (lf 13154345028) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139004465157) (lf 900827139535339566) (lf 8560181064089500958776) (lf 29139004465157)) (node (lf 100617327796375) (lf 136349911810076) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 117661971955796) (lf 2056403) (lf 2056403)) (node (lf 140204310388927) (lf 7674485120582419595272) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302685) (lf 13422362691) (lf 1302685) (lf 1302685)) (node (lf 4094074909) (lf 136350046027806) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 1130494775330652172) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 7305649320498383061004) (lf 3408175) (lf 3408175))) (node (node (lf 11745452171) (lf 774706000279355408) (lf 11745452171) (lf 11745452171)) (node (lf 954873085387358340) (lf 9298276000423524368428) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114718443) (lf 1130512369127571492) (lf 17114718443) (lf 17114718443)) (node (lf 3178857) (lf 7305703364793423233038) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 6494001592850987663380) (lf 1204363)) (node (lf 130304007577765) (lf 1135001672419213328) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 9150449847353957941294) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071986469257216176) (lf 1044926383417786406) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 9887652997286160605188) (lf 878301993499017246) (lf 8560081975002093977638) (lf 9887652997286160605188)) (node (lf 16308953267) (lf 6420241642551826022428) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206549) (lf 138550679928886) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 13959913552) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10671546503) (lf 954862087988478004) (lf 114362497499206) (lf 10671546503)) (node (lf 66524816023605) (lf 7379472335485979164702) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510338135) (lf 9372081013107238862932) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 7231916385199915925512) (lf 3293443) (lf 3293443))) (node (node (lf 125905692565637) (lf 16912769148) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523358271) (lf 8264925065921484406828) (lf 8523358271) (lf 8523358271)) (node (lf 16040927463) (lf 747675611723776014) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 7674674273965792755724) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 105564055535632) (lf 8781442895090918227990) (lf 13221568645)) (node (lf 61026049777679) (lf 1008905279020367888) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 9150548926545760272430) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727597867061) (lf 1044931880975925296) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86871016292486) (lf 1135014319085289502) (lf 8560226090190170095654) (lf 86871016292486)) (node (lf 103916265447589) (lf 9297942725255005323292) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 138551351017536) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 16846340214) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416360585) (lf 1008906383028650038) (lf 130857722298476) (lf 12416360585)) (node (lf 1007677) (lf 9297942726354516951070) (lf 1007677) (lf 1007677)) (node (lf 1843297) (lf 1130481580922486792) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 108860778528776) (lf 3457297) (lf 3457297))) (node (node (lf 1035923583015338118) (lf 1135024764781297750) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 17114325151) (lf 105564659515436) (lf 17114325151) (lf 17114325151)) (node (lf 16712016101) (lf 1130534357884059662) (lf 16712016101) (lf 16712016101)) (node (lf 3408207) (lf 134149814779916) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9597689991) (lf 138551552344080) (lf 9002758795676143108132) (lf 9597689991)) (node (lf 8781505959783715651750) (lf 1144019866924613648) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449698319) (lf 8265006135112823734324) (lf 7449698319) (lf 7449698319)) (node (lf 139104664461493) (lf 1130531062167699512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10035389073414974177288) (lf 1116987276527599660) (lf 8707755012281399296048) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 105563585773596) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007699) (lf 123158724870216) (lf 1007699) (lf 1007699)) (node (lf 8389500989) (lf 6493884492663606050824) (lf 8389500989) (lf 8389500989))) (node (node (lf 85837127663780156267462668) (lf 1008911880586788928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 105563719991326) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 1130531058946473992) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 78074720927756) (lf 3440927) (lf 3440927))) (node (node (lf 3825508361) (lf 1144052854756982908) (lf 3825508361) (lf 3825508361)) (node (lf 1630403) (lf 138550008840236) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 10403102742) (lf 16980484331) (lf 16980484331)) (node (lf 3539291) (lf 90169483231246) (lf 3539291) (lf 3539291)))) (node (node (node (lf 109960357789828) (lf 1008895937198424092) (lf 108862657576996) (lf 109960357789828)) (node (lf 11215908654132681342992) (lf 1135030259721961488) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 9298167918430513791028) (lf 5839167571) (lf 5839167571)) (node (lf 140204444672231) (lf 1130533261996294212) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12147925139) (lf 954870335063883822) (lf 129754720993336) (lf 12147925139)) (node (lf 135802505322663) (lf 9150539909450900865052) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 139652204838996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555359906676926) (lf 82472499068936) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1843359) (lf 1117002669690388552) (lf 1843359) (lf 1843359)) (node (lf 8389107741) (lf 9298113863140357341214) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 1130504670935449612) (lf 15638241445) (lf 15638241445)) (node (lf 3244337) (lf 9002749775282748817420) (lf 3244337) (lf 3244337))) (node (node (lf 1417261) (lf 864777994168942608) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 8264952088618760306734) (lf 1630279) (lf 1630279)) (node (lf 17114718383) (lf 1062939682415673380) (lf 17114718383) (lf 17114718383)) (node (lf 3195245) (lf 9002803819577788989454) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597587) (lf 89620666875920) (lf 107762072190996) (lf 1597587)) (node (lf 8707709976289488486564) (lf 900815587817930768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 8265042160611307880494) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986913395) (lf 1071947981182058534) (lf 7986913395) (lf 7986913395))) (node (node (lf 85771370446980) (lf 10940039198) (lf 7674674288259443916838) (lf 85771370446980)) (node (lf 31339638579221) (lf 8264916049926136627228) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364884) (lf 9150593966940080570422) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147509) (lf 1098992668690514000) (lf 8121147509) (lf 8121147509))) (node (node (lf 14429642887) (lf 1116991674574110772) (lf 129755660517446) (lf 14429642887)) (node (lf 12416639157) (lf 8264916051025648255006) (lf 12416639157) (lf 12416639157)) (node (lf 778327) (lf 9298276023513268551766) (lf 778327) (lf 778327)) (node (lf 3449251) (lf 8560081958509419560968) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682161262724) (lf 17046683715) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228243487) (lf 6715425585324827770924) (lf 4228243487) (lf 4228243487)) (node (lf 16577847527) (lf 828747553117241358) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 107761535320076) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 1597456) (lf 108861718052886) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 864791188308672528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560226109437932765320) (lf 9298167915131978907694) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104933028083) (lf 1071953478740197424) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 783713206178758790) (lf 783720904101576748) (lf 8707908129171172032550) (lf 783713206178758790)) (node (lf 134702322458773) (lf 98966515908636) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 9298113881832055013440) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708437688) (lf 1130534363923857512) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 237595) (lf 1135007169977540662) (lf 237595) (lf 237595)) (node (lf 417835) (lf 7822230222052832739358) (lf 417835) (lf 417835)) (node (lf 123709958095056) (lf 747682759421771784) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162391) (lf 127552476479496) (lf 3162391) (lf 3162391))) (node (node (lf 3825524773) (lf 1117015863829921888) (lf 3825524773) (lf 3825524773)) (node (lf 11806208975238779568176) (lf 9150449846254446313516) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449976939) (lf 1130512368053829652) (lf 7449976939) (lf 7449976939)) (node (lf 3375445) (lf 9003056020057410568204) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134610055) (lf 734173611149213724) (lf 8560081973902582349860) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 1144024264971190288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182422974478) (lf 8265042163909842763828) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 9298276040563618382004) (lf 1130534360702631992) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1543675923) (lf 1144008874291871788) (lf 130853695766576) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 9298023790048298139676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 8265096218100487585864) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703804) (lf 76974940848136) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1302559) (lf 1116999922857476160) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 9298023791147809767454) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 1130534357481406472) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 7674512144379207122956) (lf 3326245) (lf 3326245))) (node (node (lf 7046897713) (lf 774704900767711248) (lf 7046897713) (lf 7046897713)) (node (lf 11953940565910847266882) (lf 9371900847131911159852) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676909) (lf 747687708499165220) (lf 15906676909) (lf 15906676909)) (node (lf 3473761) (lf 7305658328797149446158) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5033271307) (lf 1144003926019784732) (lf 114360215797796) (lf 5033271307)) (node (lf 12953460909) (lf 1144052852273938448) (lf 12953460909) (lf 12953460909)) (node (lf 14430134419) (lf 9372080995515052818484) (lf 14430134419) (lf 14430134419)) (node (lf 136905775440055) (lf 1130538759554515012) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12147925125) (lf 1135002774548742190) (lf 9003056044246666379320) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 9150548916650155622428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 139652339056726) (lf 6510321693) (lf 6510321693)) (node (lf 8523849793) (lf 90169080578056) (lf 8523849793) (lf 8523849793))) (node (node (lf 123158188507292) (lf 1144024269602144328) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980123837) (lf 9150593953745941037086) (lf 16980123837) (lf 16980123837)) (node (lf 16443547845) (lf 936833944040112140) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 7674593209172499939340) (lf 3359031) (lf 3359031))) (node (node (lf 59926672416781) (lf 1008893184392282128) (lf 59926672416781) (lf 59926672416781)) (node (lf 118210990497927) (lf 7084369475098456277038) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960233) (lf 1130538757407031332) (lf 16040960233) (lf 16040960233)) (node (lf 3285391) (lf 101164599672846) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p36564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x499e2d29266a47b019491e525380c2494a8f1c3b123c5029636680a4a31301a48c451b387aa46ca942c355069e0bf2941c0210aae06da940c479098149de02d8187048e06da113c2cd24c108861108347044d1f5626c834124ee1f5293fc05d235149f602e927b8b4246a293cc57b24ad45561d691548e9f1d3c1a092778fc61e3a93ac05b248549ce29891c6a32b167c2e0856485f3061c17c9194a4e311148d4526f830e0bb42d381b4a487061c921526d8fba1f0640787c0a4d7057c0bf52218e920efa071c0e309ed125624a922087cb0f341f2517d870a0d820ddc065030e0be40dd42eb830e0bac8be526980c64632921c5a724854946034918a897712ec928526787ae019c25f840a8fef202c3fb463d8ada121c31e4787902e1e1c1a052658c421a42079c2a7090e03ca931c385058110261eb859b08621022930c18722f9129634083008943128426e84a4a4bf1a0426343f387aa0fca92ec4ed09ce130292dc56503e217c412d5259806201da39fc8090e7d495e1ea803d07e149060c392408bab16fc2ea52558c520d820b4c169016d494e12391bca4a312d427b524f8ce21592926c62506c11fa617882f706c11ea640587e90a8d06e60c381b88e331c643d4524b8e5201c2924c59b0852491e2ba85bca48b1e94038524385da06e2920c327037148fe39c8754a3eb07c41b047a5a3ea1e9291ec59d238548ee26c87d3101e1f7429c4219808204ea107c219041e0d82264c55b0bf9131e26384e50991465e0349196a47311e426252378c4215fc2b25235a46a043a3b0c3d50ec148d63a187aea467164c25483fa8607169402e840a86030c041a68302a46315cc35c85bca45f1bd42fe47ff8c421ad434b440587ae10123a1c7ff0e850b2e0318408858f0b2c1a282c6a2fb01a48be522d823614cc262522b81fa143c24f522989c2136c1d886f4a44f19ec8e04665830a00ec0cc465f8cca153432f46f786960d0c37b476990021da2912c6370c7232fa911c1e7047d488624884f6a43f020c04e521d8c421972174c6210afe1972172c2e905ca0d8290dc3ad05f54866358900ca42f020c05a52158106028234cc6210cc11a5634a85550d3106ee2d381baa3b30e9c8ec5213817207ac0418224a4230f5428383f4a41f20743c8c3410f421e423c1c8070f05483610f822703d6027a905c6930d220be426152098106027a903c14b028a027a902c47b0c59480e04180b6a40306240f58020a3ff004c2b251fda27a1abc87e51fb879e01541fd51f9851e0d82351c6a321e947de0c385a30ac928d68fb8a3b0c6a28d28fbc6370c7229c28fac80b0e511dde40287768f571eac4048726a37700448dd51f383d209523e1c8070f8547c62b286cf0c4e13da1f1c3cd07c547be40487aaa3d71b3c8f551ed879a15a420e83e2a3d7188c27b51e983d2022405a51e78cb21b828f2c11b0a6605b2052c535076e1bda051c0a3000e02928f1c6cd0a621a3437a51e18de60bb412e51df82820e7c0598166a3bb195432285648dc71b341d5852d0dea167c1bf85090dc617048e851db8a5a475a8ecc1e904f2096a8ebc6cd07561bda8eac4af23a71c7c3ab51d18d961b8437186210af215928e7c185006a160415d819e8e2701041f7471180061c4c38851cd8b8e1122206c0670819472e36686710dea139431651c9902a1f6a206c3d7097e169420651c7876a1be28e2c57507d9470e0c382eb037147061d886f289270e2c0bf448f891e124c27b51bf8a6e05fa8dec1870b3a06da126c089049a02d28ddc017016d1b0632986c0a3730a3c17e51b7a27e2bba37cc6cd0df146d61ea81850086008215ec2b5057a0d826dbc4290ebd200e2bd83f48e7b202c39e47198e32200a6dacdb71b6a13da8d9c58300860fc28d8c7d90f5146be3108696a35b10b43afc59b23511c7638e875e811b052c0464245848a090c1b051ab811602da203c3d7080d46a61eb8408a32f0f5c8cb4bcb8dfa2f2a8d3c27d2321469628284ff17d5468e5f8870717e546461d383ca8ea746443a951a188ba467e3908758a33b14c48cdc6cd0ded466636681bb0b46169c37c51978b5210228cac5a70371464e0c381baa323205c3ed518f83d2096a8c6c3d70819462e1eb85a9081946260c385a90375461e2e682048e63201439847b5902e1ed23fcc8050ff14616310865aa30714241c291818d961b8a8bfc80b0f4945f62d481b88f971f6c3e3c8170f8d1ee639c87dc8e431c843dc4767901e1d9a38fc71f0f951f363e687e30f0945ee1bd9166a2f31df4403874a8de71b3437951778f4a202c3f85175828e052c05b517383d2095a8b8c5490d2520468a38810a2df167c349516d860a45ae1aa825ea2d306240c58360a2cf07a41115165868e095a8b1c05700ee001c05b516187221e7a8afc7210e6e03623a4c7970e73203c3a447238e461ce28aec7970ef7203c3bd515b87b20f6c27b515986ea14148a251578562454a8aac28f22a707a41c083608fcf04fc28281528f3f0a1416f47618afe0fca05ec8090ec102ee05d800f01791c96392879e8e1f1c3c3f38546a2a320643b9c8010ee51db640b876ca29f11e424f480d901e20328a6c057016d452e3ca9149902e1d4a3adc7e30eb5205640b8814a28f1c8c3a75145827e024c0aa914381b245063a4880f0e6944fe5ea809314cd) (ReplayFast.packedGroup 6 0x4e62844cf032112073c82a539d8b0206829cdc3b504bb19e429886f484b309741a78258a733079c10453978bee4e429bec68d26f94e5607e849ca7274a1412b5391876a466a9c7c5ed047d4e362849180a717169c0da53898c760aba9c3c0f5270b11fc073538386fe46029c0c4dd09894dfe03081b2a6fb048417f537b8efa0ab29bcc53123ad4dde0478202a6eb15f40ce53738f0e1d9410253718c9a0b0a9b7d369047d4db62be819aa6d719ec37a53698eb61dd29b3c1a504714d9619f82aca6c71db411f53618b0215f4372535f871646029aec33905594d6e2fb92268f1b193437041ad835a486a38bc7170f194d662ef93578bb215929a7c389269d4d5628486e0a6a7040c24f53518f061d5a9a7c50926714d362bf83f0a697168c0da53498bee0ed412b806104b54d1e0e090968f8b1d443e25345843a4d0e2be819ea68303ec162533f88f2130a99ec1a505b94cee0308020a67317848c0472d850a069439687730475483e364866f050a483a99bc59f0d214cd62d28404a6670d5410f533188f2126a997c34f043d483e90786eaa65b03c40ab532b8b4a49fa994c58103354c9e22484f6a64b127c24d932380824512990c03f03314c7e2bb819aa63b019c203531b8e6e1d6298cc577262f00d40ce520b8862482a8bec6610cb60a3c8be40e181c20a62834c06120d14c561db85350de94c4e29686f4a623018c93d530f8c0e088a1f2c48707c90af60038089057a067a400c06110014c3601d819ca5eb160c97a47cd8f9a12ba975c03f25d54c2e002819ea613189414c5307836e45540dc5305807e160415f819ea6071f242555301807a0fba97fc58300860fd297ec08723994bee37f8a4ca5f3156c2a58660a5ef0aec0cf52f580860fca979d17707c54bc610a861682d3017c0b452ef8aea10cc92b476180821d82976c10f094e4632975c57725d30ae40cf52e780ce1d7a96fc59b25bd15be2b783e2a5cb040c16252e3851e0bfa970c0630ebd4b7e21682caa5bb16a40db47ab8f5601c296dc581033d4b6626d84c4a5af0e048b352d5822a039a969c03500b64b3a968c57703394b3e2ce8577259b06e40db819f22aa0672965c583033d4b261a78222a58f00dc21a8076a58b160c0ce52c3842a0672204c05d08114b061e48280a56700d40cc52ad80ba1d7a948c05d086201da843c78105bd41a612985a3232520061298800a057421c8154fd79fae41fc2289291255a41a2109c2130b8a4aca95fc3a507954af63b4872ca55f0a3c1605069a55e41a295bc5a7036d48de35285aea0d304e4834507d852e4812834d07d256e41a28c5c1f10ac941f691b805b20fe20148c5907ca577194c32883f4a57312641fa52b7a46e016c8c552b58b924ace04281f4a56345dc2d751af8b3246ba91bcfd7246e4abe228907ea46f4a4491b92ad886241da955c3b106c14aa628486dca54f159c2d752a58b424632951c50709394a8601591eca53f0f2c1a282fa87cb15b41f2529d86860c1294dc5990d6e16f2843c4a9210d4a667ea8fd9039a3f4294bc4e50a7d49962cc86b324c94a5614a80e690132024836904f03924162948cfd720fe4a449059294a52341fc948929588a241da949c05b10094a4602e87ed246f04e491b528f8eba1362946c32706014a2e2ba803707e14a2602d8076902f205c8355237a0d642040e690508ec312643b0523380ba101a905c05d0fd5479e2ba83f0a3c314d40b6516d8a5a14fa83ec45108a641f26f7cdeb1bde13da83cc3ad22d941a683c9068a333168420551618d8a188436151458af60fc283cd05b03be41e240bd08103be4172407d077082e4202405c4e5093d2026403905f038a414a403c1cd03be4132402c2491003168c0db47ed8b52102a3f5c59b08151f8e2d3920a8fc30ec48f047d986e645123ebc18723311f4e1ea92368fa30f3c91946a38d421a8a3dec6cb23cd1b8e37191da82a704fc0a94161828205820b3c14102cd1b6636386d8832306040c84155827e05520abc13f02ad054609f815087bf0f341ef43e1879a0f823d0c30922c105960a0816482c705040b141ab830606aa1fdc3cf07f51bae36486ea8ebb1e843ae47518f421d4239dc7a10e751e4e3f187e08e371e4c38d47178fb21c5a3d8c7d90f611d163ec87448f6720043d9473790021cda3bec8070ef91e2640787888e2b203c38a478b902e1e2a040c81701011dfe40b877e8f1f20143de472f90161cba146c8090519151e3f685468f1b1fac2a344d98fae13623c5c7d109b11e263e984d886831e3c1a047798f160d02396c78d06811c563c48340851b1de414640818e5a0202001c71500051c5e38b80028e371c6c00152878b421012181c3d706050b2e1eb82caa40b1b3c90246f78a5a1bda8f2c14723c947361ec91cca3bf149c8ef471387aa1c4a401c3d5100547161ea91c4a38701948e1424d80c20932073c14901cd18b6367862c83eb06240fa46f18d9a1bc237ac6cd0de906de0c381b6836b061c0da444987b211220aec14502b906860c281a0833f06140cf419b830a066a0cec185033906ce0c381b287df0f541f743f587aa0fd22e5c6d10b951b8636586e08dbf1b2c36f46dd8d961b72205c3d708150a660c5829889030f6c2404199830a06620b6c14702d91b9636586e487e30f541f843ed87aa0fb217cc06505f1)) (q (ReplayFast.packedGroup 6 0x51c9e8807f004a3a040248e9d0096095c05f84591b4d012e9e880251a9e01fc740804b1c664f1c92d8095009a05240a581d303ba41fc72791b5247a490c7348dd51d4210543d5404b8292052c9f191b51af10096012807f1a9601242278d5c809338cc6ac925b27a201fc2ff8094804b4f4403f8e971c664f446ac925b00fe02540128d7b0bfe113c6c540259c66074c03f804b009238cc9e893c724b601fc04a8071029605248da8e631a5a009409e81c703ba382c724859d036e06e491e92eb04520b346e8807d1b7901c69e880491c664f1c92d807f012a35640ee8071012e113c22885ff09ea0d6c275835109c613c40a5814704ae36d204bc14b029246d4012813d0b3a06dc0dc923d04520b342ff810d089e025c6ee8d2f00f904362278e7880e3013401281c71c0a492c397807b1b3e20042278e5c8093009471993d11ab2496c03f80950ae207dc0fd80490e5245fc038804b0bfe052c0a491b5279600fc086844f1c92398c6de93c507ca3a42086ce79012e39741f293c51d91012e27a84eb09c613c40258dee80e30774719404b88a24f52024ce3327a2496c03f809500e2013402580491c16374491e80ed83ba3922038ce33004a4f449e38070812f37ec72e92eb1b9502560a48145029636146aa8e9b1d0e00949e38419079e013404a81fb1be606148da843f1ce62b8c4b589710122008401f8dc7249645fc38880ed07c102566c28d551d363a1c9e3804d083200940a481450296074c6f98185236a10fc7398ae3178a25c4010803f0326371c62e80f100e21e941f0407fa4b638cc3f58d5500fe052c0a491b527b901fe719925b27a21fac74d8d55278e052c0a483d727d6061c01080230b5239cc20f81d31be600fc6e3807f1bb6089c02480df00e21c9c39f92ec80ff0bac9f4407d8092037c03887290e4e1cac8bf872f0e7e1ddc1f183e1012a025c087810d04ee15042a18485090603c403f807d029e148c1ca828d0fa936de31f862c8fd74fac9e884eb09e236dc9f882eb248613149d487eaa7e338cc6a881dd1ca14fbe6828d010e0632ca9f6c12102754fae6a88e33038e384a9f3c63f0dc14f866ef81fb17894f469e8925b1ae2355471984eb09e2071c0ee93e11c2e39542d482eb1bed4f4692d8d7127ca0d6c1a88e8727a24f9a9f4c1dd1ca94f9e92d8d7127ca3af40a5814708b202fc6d74d79804a00a46bc4dc387ca370a9f2c6011ab14f8e01380251ad14ece01f93b2a7c3071c0ee8e17248639529efce6d082a3a0a9ecc4211cd94f568ba8d90a793156c2f253c781a603346bf525b9c6607846a84eb9857e041a72cc5c123ed386e1ea83d7088137de262918c9bc7076c6f147ab8f561f426d9c64b0dc1363e3748cdc9b13154c2f24d718c1635667198d8f06920d6c1118d711bee356401a93c71b1245d49ec8db29bef363c1a4835b044635c4006800b1bee078475c4df783a637dc2bb84f506b60d440e381dd1c3639642ce81b727aa15942e5880124b5363e6b8834906b6088c27184f11b024f2401b8035006612740ff8bcf141e4f7c06191751b1d4f7e0a28a9b06920d5c0788ba302720b0203dc07b018602529e4d3c906920d6c1118d8103fe45d469a93d98186283a9ebc0d1141d4f269ec93c922ea07846c285971b0a35c4005800d06920d6c1118351038e074c0ee8d6d1ad24f5c0db85770ab6496a9eec1d31be53a5e74184191d2d4f6e3838bd4a7b303340ff834906b6088c50753d586ae13c492193d4a7af0d5c2788d691b0a35d42bb859d248615949ead3c50c594f4e05b825aa7930d6c1a893c927a345d412d53c986920d6c11193c9278e2e441358a0e9b6b02fc6da53c99ae20d241ad8223006a4f246c58d5d03fe033450753c99ae200d41a4835b04464f2469881c71ada06dc2ce81e11b094f260a5814703fe2e449e480bf1c3d4f265c884eb06a206dc2d386f90bda2f629e3d3c9278e36229e4c1fb03fe37da70fd3c9046208b470f53c989ea13ac27184f11b2a08bc6da4e3b8296051c05f4d7186920d6c11193c91c7635c49e98de304024f429e9cd7106920d6c1118149028a052c0c28021119e21d4049883ea79705240a593d4a7934f2c1a4835b04464f240a4814b27a607f40ff8d69030a00840ff8d6d06b60d448ba82551ac608b447953d5833a06142a78020a7a70d241ad822327a305240a588cf119600829e7d3cf037a074c69f53cf9bbe071c69d53cda79a07540e48ddea79b37cc0de8e16a7970d241ad8223279205240a58e1b279600840c293cca7970d241ad82232792386c9e593cd837a37da9e5c54f03394f260a4814b030e00842a793c91b124f2c0ce8df6a79707ec46753c9a79207f446753c98a9e4f240ff88cea79306746b453c783fa35a23dec50d070a1ef29e2c2bb03354f0e2bd857909354f062998681024a13129dfc38b0a224e7c8c0863f27611e663c18798a77b1b449ddc5c709ed4ee60c4818704a94ede28d86c9027e13fc3c453b588f212729d9c2bf27394ec62ee85d70ac94ebe32386570ac94eb628b851b19894eae2aa85490cc14ea6222843d0b3646329d3c4ff22311cee39d87e4a74b09c403780dc841713b427384c4840f082c19a8206a2330dcc0498154a20f441c79d841522314e8e287864b273d4e862e18448a73f0e2c370535f8a224d7a9ccc36704ca) (q (ReplayFast.packedGroup 6 0x11c0258d45044e03b403f802500d2012c6a280ed00fe00941138061027a07846d78e8708b2114475e86011d3504f60258d45044e03b403f802500c238b46cd845908a238fc3008e3081db03b46f18e3681db07849ee404b8bfe012c6a8828d01da38fc0ee8e5c81db012c69a807f1aa20a34012813d00d203b403084590e5d03b60768e2c8e5f367c0ee8d9a851b1cbc69f85711a6a01fc0128005033e13ac1a884f10bfe1adc94d828d23360c7434a83ff09851cbe3978d3f809634d403f8d51004a0194097813c8e5f34d403f802500960d6c1a881471a7e166c2ce85970e5e01aa69fcd3500fe009400292d10ae2067c00a818506ae13c469f82bb0c5a4d5a09ecd4b027a38026a5c1c70396389a69fc35709e234d403f8025000a4b442b88015009606142ec85650c5a4c1409d407f807601fa69ac04b1aa237c40e98e32808f3aa4306804698bb042409d40bf80863172023cea90096011c6a88ea3039e384a023cea91a7e15f410b8d35278a3174021803f004600ec02580bf1aa236a40238ea31cda360475893d9018249146e14d3f9a7e35160258d509a7f3a8c0ed8df09a6b012c69a8d319a7e34c46b84d3f9a8a352c6aa4d35809631743078d3b000a201405f8d349a7735646aa8d3f039a351269acd351a9e34ec72781e31d35353e72e81e31d7934ee2298daf03c6367a69acd4f1a6a114c6ae47199af234ec69f81bf1a8918f638c863c9ab335646b64d799af2075c0e58dde9af338140e08de69ae339540ed8de69a63078c6984d6d9caa073c7024d5983c6072c70b4d4b83b2078c69d4d319aaa075c6f9407f8afa086c0ce404b809604e47288d310862352c741805b1ab238cc01281d100fe37c26acd29324a63ab422c8da89a97384c0e281bf1c6634346f84d31827234c4728928900ee015c02e8e13037e352c68686071bd6364422c8dfa9a9738cc0e28e129a630014018860d0049012e09c804b1d46394401a81d91be1012e7518139009634c46a58e01039a389a6a5c1df03923812698c05b1a5f481c0124d2d887601da025cd0d1be20764025407f843601fa686c03518bb085c9ba449989323ae24b5c35b069205140a5809f014600ec10f48f78062027a125c24b01751fae0318442817f091c05f47d5a5ee067c3d5c2b9093d1e962948166817f052c0a38061017d09de146860f04ed1dde2d7917725411ca63948a5114ea1c0c53c47298e52295c3868a7c8e531c143808a52851b051c394835b06a20a3401280610e5f095c05d472b89d60d448cd472984ee183c146860b02723544751835b06a2096c39481e11b351ca63948727044d1ca639481e11c7d1ca622c81e11c591c9e03492dc8a871e5c1df45418ed21e6a03ec0690b520bac03e4485a4861312241c483090a03040628d4e890b34c40648d7e890734d46b180cf1b4d0f860a3817e851b180413bc14509d6138c0a3853f02fd089e1138e0103c2385a113c1c7039e38da0a7c329079504f60ee8e04821b19e426040979c66025c08680c3018e34c2086c0971c6600940868d311ac601840e38d6c821b025c71980cd1a6a38cc0668097004a01840688d4f012e34fc7198025000a0d6c1a493cf03923554968860b0445025e719802500b6015c09c80970186367c0e28d94812f35d40e28d6c812b02bc59840718aa20082024c57b006e10d41f840258092009471981df009704e47284049804a012c08680488097012c7198185030e4f32024c07127ca0122038c04b004a38cc6ac807122ea0d6c1a8825b00963af471d92dd1b5e116474340719d7a39cc1ad814906a2138c278814b1c2e095c11793cd038a15f401a819f1caa00848e782b91d82128c6e3848711ed012e6b880499ab201c402580490bfe3a6a024c0250092061c086804b1cd201c42d18e331ab2052427584e309e2052c0dc80950afa00d40cf802107ae3a040ef8e4f2486470c8e782b906423a846ea84cb1d3e370425184a90d42121c6864095809638cc0ea907e8097052c0a48049030e025c0108e330096025204bc13d1c66025c024802500e2200401a81d51b2211446f5413d809200940c380710b4605240a583d7004201d48d440979ab201c42ff8ea2812b01c46ac80950bfe361204ace33009201c44008d63004a061c0a4814b012a00d401083d708a235ea04ac1d51ad101c6038861a80ff00d49e5407da48637da038c04906b60d440a581470b3a4f4c0db404d864e048434082fe809345d40268e331ab201f41a8835b04aa23c40248e3300fe03441a8835b04aa01c41a4804d043a00940868097081e025450381fb1bd210746f9409589ea13ac27184f10ebe0252086c14902960f5401b8020812f38cc03f835b00e20d24026821d004a13d427584e309e24f3404b8431012b02547054097a79a13d427584e309e21d7c9f08095837a37ba03fc04d1c6635b40de8d6880e301248ba807106b645d41a4804d043a0124719807f03f64f5a03fc4511b2101f670f85ff2799013602480251c6635641ad814906a2052c0c28035004201348ba825511e6387c2ff807d08a2365203ec22d039236ba038c4511ac501361eb8e331af6012e068883e809335fc7198049018645d46d34049a2ea38446bf80251c660d6c0a4834906a2052c12a8da7045a20ac4138021006a087483f81fb140d00961ad83510296) (ReplayFast.packedGroup 6 0xe048b49431285618742ef936525d950ae05285f30bde4c54300942aa8633f6ca17c1cd1fe950ae0b783b7028e1b341c0916926ca4bb40ca920d000a484a9b2c381076e051c36682930c420d8416282c303d6040c97f93650171493e927908ea8030edc29a85bb014a1b14834942b07024e341409400a85b02942f7887910ee35b2a15d3150cf202942f983b727ee19442f78227231a16ec29a81470d9a45a496e87d302da50a60968440a84f485c00292148c7b187c350863ca84b23542b281e711f5387e1c082111c3d508e1c085df032a089296ec0a50be617bc6b6822725b950868ba91fea83f05fca0ec38107620a3c366814501f6050c1b082c1032a08440ae850f0cb6155434282fd05fe506e03281b6a83301840db53dda3aa2fa458193dd0ea9505e32d82c4a81f4e3461e8be916060e4c9b1c1e726c638fa8bac5bb0cf61b0a6d3d1751b4e34146348d83281e360c9e68273282d4e7e5a78527273d505e9ca85f706d61c249c88c9f16fe14540568167282b45243ca9413861e0efa9cfcb4f273e059aa07c5f7076a0e0413d81e9258a503c9a4817f238e480c07d941189b60572a07c27b03d250368b994098b4e4f3a939d14b02c145d66d38d0524e631a28a9c28f0bee0ed4366827b03d2454c962934922e93a0e7418b1ea4e71b342fb939109d6455428a80a5279a34045b68395015a0c6c6e0914b02cd369e682937d18d2502413d82611af219dc2fb939109d6139c6c19273076a4fdc2dd86cd1b4e1b143288bd3281a0e0c8b4940f0c1e4fcaa07c98f2316172c2b2540da7e6119c5b693f515da502e05687d8a81335e433b85f7244e16ec1da861528121b1432885e503e24f3aa04cd790cee17dc91383b5280f07a49e7540587260e5459953c58fce4f129b2c07326ca045a0ddc1bb0fae01846ae5069a0d21f5c032816ca803324ca008c24a8070c3c6035401834a0c3c847518b86aa0d1c1ad918aa7ff0a4c316463d8c7a0f929fec2c3058a4fee01f819c91ab234c46a8564a7f3194436253f78526190c8e553f58a0a2bb2939c67924e54fce76493d507e94fc61878938822f14d408b816ca7d705140bf53e38a6a4f8a9f4c6510d794f961c0915322d20a4c2b253e3825205b29b7d1df073e4dba9b1d3630e8d0b5e11c82d702c14f868a48166a7bb1ce471f53d9811e05729ebc5f70c353a6e3458e9aa7ab3b240028037231a110a9e9c0a502fd4f46391879ca79f095c9a9825aa79b1c245f453cb83de097a9e3c3b50d9a1a2c342918aa78b1c24581518ba2d2462c1b0539f815a2d3a9cac39507222d3a9c6c26d04e62e5a922c36b24894bde1c992f6a6fb4d046344e83872a3a0a9b2c06308814d5e0309242a6a701840dc5341a51632ca927c709249e30f299dc5bb0c354bde1c88c06a5db089c2b292dd803602e2962c3b5231d3af636680bb076a07a475e934924054b0e1498360a5730f541eb843aa5170cb48ff525b8156059a929c10b02c1493e0d28c9ea49715342a486968f531ea416452458e1230f48ea83932329481e3ca91490e1247528ffc7091a0147f61b0916903da1592750c3811d41478605780ad1665475661e91df16fd46d60ca8220a2ef02bc47d42b187021b341da85f704f607a48b99349043e0ac4921915309d61be23f5d21322ee1faa8cad14b077d45de02b9212a2cb00f41fa46278c4e15928abc0571ab93b26222843b00ba4632760c05b03653af60f48381008e455c10e4eb9867e08ea044c08903e93ac60568ead8a4e059a750c21f1d3f0ac41b04e9d8a6a0edc37c4105820a05722fdc5fb0ac93a6e34285649d2f11ec24d4e918e1231d2743c52302cd3a0e05681669d031e541df4e7985021872739c1ed0b9539a63848d269cc700ec9614e5d815e08fa72ac10b1c9f148c0b24e498206128271fc505223138ee2b28e31035e0bf23d4c355044918ce31987a89c6f17141b04e33831a081a718c6750cfe1592716c76d0f29389e0d290a09c3f05641604e178b761b0a708c16f1705382e05782389c0b0e0413d81951bf707a410f4df78be217d42b242bd82960af26d4c3a71b5137ce2bf83ec9be316249534def87624df26f5c4792729050e1c193408103050c040480783b2201a6cdc3851b3536461bb8d908adf00bc2b74de98b024f121f2c02d07c9379e2bb819e8fa3014c3e84de3a3fa1a8435490fa9ab315fc6ac4ddf80864b126eec37f2719376e288939e9bab10dc94547ed80d21fb26e8c3ab23ae465437a4dcba6ca080a6e3d1b324f208726e1c52d07621bd26e0c36704e60efa6dec5032231360e2fb80a49b03360c6c084f69b6b47540b24daf82ce4c6c06d4da984fa45941e54da789b6139432993529b3f04641d782fa9b37193436f408384ae096c041933a9b2b0e0499982c29b2314140aa4d8b88ce03626c2c6790d7d35fe07e815c9af7179c30c4d79876a17dc3794d718cee493a6b6c3b70a6a029437a85f3249d35761db91e0859f0e4413281e7077e0d04167823882d705ac1da80ba9ab3010495c4d558b4e06e26a7cd4f1aaa07840e78fda9aab3fd40e38fe49a9f3ba477581c91de5352e77481bd1dcd35167e98fdb03823baa69fd0110d56403269ac1470176120a397c0052351109e09684c4851b01849014227802a47fa09ec433228903b631085648097109c8a240479d52)))) (q (q (ReplayFast.packedGroup 6 0x3a0e1c081950ca20b0a16bc14122921db416b87869c3f47843d24da78a52496a49ccbed1c7e2c1a088c1110e2d22b6187806f077e4f4406d47178dfe3412259c05700ed086e38b8ab2822f2a3c0558ab28223086c2f38111022e12cc14783b10bde1b340bf8145070603ec0a1836122d20b0495a81f50b02057400d8e9b245112ce1d8828f023205bc6ae82ff014e19ec384940e822f309410d8111022e4f3405d91e1271a179c369829b0dce083425988ad0d86181c7f948d58eea1d6c8ef48ada3c2199c33c920724e512ce5a78bb103ce4dba08bc1110436179c369829b0dce083429a83b702de045c053816d23ca04240578b97183e2acc61a846b1c7e0fe428f87470f6a1f1c22d84d509661dbe3339314822f05bc088938d0da60a6c373820d1d06086c1db816f25ee04449c685f30bde179c384940f27ee045ca16936311a9045e0b7870927a6503a088c6d3070204441478da707620a3c1c086cd02fe051407d941d06c219ec70f922902b904461c0821b0be617bc369829b0dce0834088817f028a03ec08b88f911f6500c8af856505260b3e32182c4822f02ec8f092f7070217cc2f7826d022e457c167834d05820b140c286432696159449c93f1089b06947ee42cfa3c20e04366916927ee15944ba88ad08d6149c0378dae822f09b42264111843617cc2f786d305361b9c10686cd0a6a0edc0b781110ede307c08b94030cf248ba08bcab30a0a11ac47d83b707021b340a391690a6a17cc2f785e706d630d41fc851f08c61edc39c815301d2500c917915f1ae104461db83810d9a051c8b4821b0a6a17cc2f780a722ee05b48f293e3022e04449768293059e457c2b252ed87020d84160819324011dbe13683b70d9a051c0b792f70be617bc2f3836b0ede479497683bf262a19e492752ed870245a43ca87970f361db439c8737047e07941b0829325da508c0478d9101b211ac572476f84da0edc1c086cd028e45a40b792f70be617bc2f3836b26ee1e541df93150ede4fdc9f893dc8edf1dbc34b537784da0edc1c086cd028e45a429a92f70be617bc2f3876d047e07941b08293059e48bc333937727bb15949e9c6510b6e1b129bbd0691271457e0ca8651058d0b3e14985f30d2e4c5210dc21b244e0b3c1d8828f014a457c07d8383058206340a286cd06c207948af938d06d61c248cd8be923aa136c3aa815d0ece4dda8afc70927b93a0e5cb8c1f156614142c8c46b0fb10b3e10d92270da6507c1c0828f1b4d086e05291e10da60a6c373820d04364f4c64980fb070602949c692f70b2250cc37986f1069a136c28a82c102ba063404782cf183e2ccc0b3846b0e47457c3ac42cf86d61b1c39187590eb61cdc3b98b6d01b20504167846b17911c8e0b38e8316ca079c235820301b21c8c3b554338b22029497b87952292481c59981670a2a1bc2903c7952292477c5b64591814a4bdc3339207279a19e4a198c1f166630d4085852302c21d643ab87210e3e1642a19c6790cce49ce1b586c716da05048ef87590eae1d6c3b987210e3e0b3c5e48be10a4e042c2c8c59107f213542595207814a4bdc3ca9149240e19e49398b3324a630d2939d2070cf21e5433380a5271a4bdc9395207814a481aa18cb1f1c7e2a3aa15cb971c7e2aca9b2d3651761164623583f908b9086e2c886d305361b9c10680a50de61bc41a684db043605fa646cc8d169e01bca08c46b1b5d086e1c080fb02ba0b0410d821508ea18622c8c2750b21500e3848c3c8b2302948f08590a38f452c0b245918b2219e433380a525ee0dac8e392f724e61e54649836b282549ce8a49069169e508464e50698efe1db40d2830f20d1471e6038b33186a500c0859273077d1c5e547942115f91646052844da5ee0dac38491d522921e5492783be85bb11e49154235867e08d416e428b873e059a144c239067e0b820d4cfed26fe423a040c28f028a0e0c07d8143058216049e3819d238e00eca084027815e0e640f3826706ea1b1c09f850501261f6471f87470e9a1db43c387370ed208e411f82890516035410482030b2206a42f4844d0b9e009c0408716a84302ac1cf8e86a6fb05fc6d3c3b10d9a051c6cf811906c235740f5806101711bbe659820da6fa31a46828da7284208343774ead8ed21d32377d1e10dde4e3475693cd0b761b0c33b80bb050206d4a1853cda3c20dac36393cd0e1230f464f8b7f23aa05049cfc75922921d6c3b98795059d49168a4939e9d5b02ec1408fec8ddf1b341c08ead249e16ec36186c50cee19c4328817f028a03ec9f892450bde1bbc8b48564a48b05141c086cd248a45a48cd93590aca139c739524587020d341a782c1030a4d642b286150b96085426f815c9d5b09d405d91e125ee0dac1df879522924e7c92285bb0d8619dc0da8fdd034a3ab45995401814e3572106d401041a05bc38480a5187a179c057940ea6cb38fc567524f86360c3c64f5069a67a0cfc11c47eb83264822106c3b7028e1b341c091692802029498a85ef0be641a430386030c121fac149862106c2083416147eb8d2e47941c092ed032a1faa834c0a502de0edc29a90690be617bc2f3931504ea051c366838122d2500497b924f280602bc9b285b90ede4f1634b92ed23c91dbe1b582930c420d8416281e501d208fc3b7873927894d9605285f30bde4c541db81470d9a) (ReplayFast.packedGroup 6 0xb869a882e0a5833e3478e80c11fe5493e1dd8080a2ef19ec98a4e058bbe3812716c5ed1c59041628781049d7b4e2c8c481b300ca131a716c0af04812a7e1478e8322aa1b3c71641119b4e2e02040c08102222a7c75e82730e06376c9af864d0bc22fa275eca9f01f604441c2851102ba05bc04083970e06376c9af864d0bc22fa45bf83671d7a0c1c8afd3cd077d3af65f48397279a3704927807f255d397658f8da7172d2a7e13a8081153e0cb472e4e33a2322f4a54fcebd022202043818a9f1a020a3c7194a9f95da04440408ebd072e2a7c3cb93a5249e19346cd8e3327e2062c14993b10b621b12719c3850c9a366c2ee93fc953f1ce454f8bdb1c652a7e1b48367153d3af60888541010239763818d009c5b0a3c8aa83ad0da238ea19ac335077d35b63298103058d23ee2cf869a849f1c0c69240818102093c08888fb1a092c162ff86c491f719341c286e109b64e5a43cc2ff023205fa088c1111a050f862dd8442849f02041968111049e0a3c1f0864d070a341433d92290dc10f866948c3f076237bc33d826d0726346c17f82fd0232068c5c080ab28421d643b982410bce489a127c081049e0f8435ec64d1bb50f861278111187e09b40b78b810156328497b830f1d79093e682824f010219341c286e10d7a4e3427184db09ba366c97b832d0222500c2ee85d707c239743a3876d10f205fc98a83b727c619c48b492dc90f3366c2eb85dd0c9a0e1437084db058e0b140c2834d05261bd48cd86771ae2179ca1288fb22ee08fa35ec24f010215062f08d9a87c321e443b8d710de21af49ff85970ac9093e97b8081022234a4650824f187e09b4694830f1c59093e0888ca125ee30fc1368b0506d20f8412787390f2e504a1f0c111065a457c4e389c302fe0ace05285ef1ad9093e074810302a6140c68840818222500c1f08145070603ec159828f063e050c16085810a8245540408511261a0572040c28f028a0e0ca0183ad06c2455407d831f0582050c2c08d29138e4f1c17e824f01011506159828f07c20c7c07d8383058204442a0851102ba01fc9af4541863e0a3c07d8383028a500c6948c3f07625074136836117d607941b3940d170247848ef936f0eaa179c3b3919b2582136c9ec42b387c204442a082b2a5830b041b0818d03ca080a922c0ad0e4515062a0935f02de17849ca92451946349c5c18bed062250da922c5f7272214549ca8b6d015a059c8a48795249e37045e945419a52328495a93c485670f8407d83830222507c288815d02de50b46ed935f0b9a4e3404792f7056615041888c3d17d22dfc1b381e72732134c3b24541a5ee301c5d89399248a1d92159c5cd271a023c97b85412872509c1599433258250d2a1cd2f7172e50de9e68dc0a86b02ac7f9543380fe0b022a0cb33163e37042a0939885670acc05d91e11ffd50b6a0f94238bc24d7aa0fcd2525ee32841888c3f04da05bc5c080ab1d7b30fc75e940f0f2a0efc19a88d591aa08e29bec16f1701134e8a480ab05af0b5c2698166a517456c8e84e9da47e3ac2719c7391cba1d9c1c2928b17a619640498e3297b703a4081815302a2140c0498bda9cbb14349454e338dca0b1c2e68e3283770edc29a934b03763a721f0c11128063974147831f26fa0f849ee8d291a4e2c1c5f68385012609cc051817f028e367c122831b1f0d50461a78224a81f45248ef54038d9a1b2c694537d9cba0a3c9be94030d960e14682817f281b0ec40a38119014a0d846ae85ef0111500e0888e5d1a5205fc14781191b3e02944008d5ca6fb3974147838126fa1b2c2f086df0c8e195ca01537d8702044472e828f26fa34a21f0c3e122a9500e0bf81470232367c1d7836105fe169c0f68227036d397672e8d0527bb360c0bf53c5872234a46928beb1b060c446e093cd17014dde13a83be9cbb09d4649924f25ee04449bb93a50f2e1ce47168d29160e1ef49454e2d82fe4e9405285e71c5a1ef472e53a5877e37041b48a9e9cbb1e543cb876d0e724a2c5598e5d153d4a2e6788dbd17a538b65f5928b1c5a37029bbcd05022205fc366838125ee051c1db80a5262a45a42f785f30cce4ddc2f086df0c8e195c9e25377960a30fc1b480af26930efc8348794a51730fc5f58e5d83ce397275ec1a5187d04469458110856309ec2fb82b126924b142e68ebca6930ecc13d81e90bee4d2474e924322e5454e8a48c8d872a3ac2088c6ff022122b68cb84c6841b047c1ff84c682234ddc8a98111041a34142fb828f02860e0c07d82c10b020204006819c841b04448a993770da60a6c106816f01f60e0c1b5939504ea32346738ca3170611ac05688ac991b09d49ca85f72722136c28a815d011e4f449d29395015a3ac4a0a8c8ca74b4e545a793a5061e1cdc3cd83bea7a32f2458f806f015a50429e6c79522923ac29d2cb6508d64e929bbd15302221b4c14d86ff041a05fc6c18ce7160e24e45f6846b01261d3439b93a4a6c7080c0c682c6a45f04b46ae817ea2a7044491786ff0e124d8c07d814507020a3c1d6915322aa050c16089c91396349c36786d10b0238ea9b1c6ff26c54ad613d81e9256948be08886ff0e124d8c1c0828f22a627244e58d271d0648bc0bf536384f607a468292b5876a17dca068d78a4e70c3c49b525b86021c9c92f522f828e0ebc08c82ff1c62481e36881ed06c1)) (q (ReplayFast.packedGroup 6 0x377c0c6942706f2387c08b867f1a7606dc2aa85530cb607d47fc836109e2138c24e4ff989de138424e4d3b80c238b417e81210c421a44932855303ea34ec7fc8da106c13fe669d8ff91b320d8233fd003036e46f433f86c2a0070bf43598fff1fc63fe60e681cb1de5387e6208b330746387a011c58100c206740038005016a00d401d943f031a06cca1680231ff2478480191af169e512c8008eed039e3f725a7cca126ca2d3c3a3839f0a4e4f828d7c60723ae1bcc29891aea0072acc6038b97187a024c1898f529ff350b4a139443022e51540d28fdd288a1844a25402380c216040ce80350076001c00280b5057e0024a1f80231bbe06347fc825d024e04ea7fcc1b3285a509c7fc85cd0c1e400c08b9455034a5112801cc3f15662e5ca1580930e9a1da41034ff98d3a06cca139443022e5154a24944b200640047768ff91fba159c2c6842125e616baa2bc0cf1dd95156650936519462d3c3a383a12292369aa25c1a51fca078c7744117822e02ac5c09431163e0ddc3a6809303ce1da41015449836650b430891e1288a069464954459e9e3f840678ee8a887301c620839d1c3d50fe1d283a9036602d41e1942da84e5124a168ab3172e024c7c381cb1dad50b6a139449034a50b2a1ec0931ea150b65a780ab2889387e61f8c411666387ca15542784d609c45cb541f815e0362a04c66d27e311dc6dac5231b694d1e8a080dc80c3018404093f0a3d347a482f93471e3d47a68f481cf03b641329f8c06119654fae1cd8dae8fe71fe43f953e586aa0ad410f53418d964c5405285350b3e4a2a997c0c11e294bb613a826b18294b7699783caa3d33bec0e18f0680c30ca41c0806122af0e9c13c83ca80c305d41c08061200b0eac9f841a98702195c2f186de80c309fc030838107960e946494061859a06a403081b52696167415ec5e10c2906a60308179059a0e042f0854123020f2c36f84df069e191c32b821f044606140c9809f2412006c0d48c3d06260af48b79004857b186430a85cb0aca16cc23a41a9834a0af2030c06103520e9c8a84d55898e016c6aa509183ba07840e390a28fcf0ddc3f34e059a064bb466541a9a49e06a46594e0184d606940578fda856316c436141a980c20f0403083a51c02068c15881b526fe3b042ce83a5075230948f0826b0351380603083a5192601841d482b11c0a380415e8c249c3f1d1c8a48e1e9f9f11f4339864327fd0af613582bc9c0b06946124e0180c20ea405d4a9f825a131a158c3c300c3018454f82b11c02493c6658a9f25da340a54fd09100c22a7c36693e500c22a7c2fb806122ae424454f81e928121bca54fd09122ae493c700895712b6018454f81af1c0a3f3a54fce01249e2a7c4ab895b00c247a48ab80612122493c7008ccb03d24d046814a9f9c02493c665895712b60184681814725ba2a7ca0e52dd828e38049278ccb2122455c4ab895b00c207a468192dd26834f3c2d3859d0df61b0c66352ed865a507290bc5312721455e9278e0100c242448ab917312ae256c8f4d3eb25b9455e9278e0112b6255c030909122e6051c96e509184f601827e7d3e50d9e1b442b24f3588263cd2700c3291c0138b614782fa9c03018413c945498bb30541358fce900f50fc6634061900e01849a08d02902701648ab48078652018215ed1e11fb506c60559442828709ac0d28f06823b181421e410590261b62076c09f04390186a1e924f28ae041460a895712b60e04a13826b023a0a3c0308b5b02fe02ac0a280fb0286481c1608195057a01940d880ed05fd0af60db859d28a20af4a254061851e305413581a3100e01840328d5d05fe332c333941e900f0a3c0db85a702320bfa08ecc1504d606d49bf859d015e512a082d24f28ae3054a1e810519060a3c17d895b025a09aca23942d02fe0474089814525d904169279457182a50f40d2826b100e2d6c0bf80ab01f63f6c80b810500be015c62e902c820b3804701838123d2485c1b0821d020a0ad465d92ff2136121c8484807a49e515c60a81a5287a09ac8478313198e38041cc895712b60e04a2c8667100e481c7418d711c59516684e931505aa332c816866f02363302403d24f182a09ac4ab895b1a060a4c40386b30b32426c36a93592131201e8479097100e0ad43625457a87a51561c083caa8a73bac7a880cf1fe1351ea288d4703be355aa25ceeb28963fb2a28cd431c52078c71c5005988219ac8f09004a89f19b486754279d82016c1479426a89b3bac76b80c51e3506a677581a92897078c7fa54499e0e3f6c0608f78a88f511c71442bd857a02d2a23ce030396350aa22cfdb1dd6072c7f6544381763f6aa20cfed1f8a0b447ed542f9fb650bc7f64fcf982a49bc0d9937f190601941968cc71d7a3304336944116b602ac0858fcea88330546418399034606ec716ce2d199550fe0378cad0df61bbaa1ec27f22a150662d39418a87703a416054398b321a4aa1ac48109ed50ce6c8914101a950b61478d9ea84f06dc2d3812d05fd5096377806f1959507e1d08e2ca83b1bec6635151a49e32ca716c5ed0a4a38b48a886eaa81b0a3c33d82fca807179c8cd53f184fe0f2a9f2d15527c7011c04b93d98b9a25aa976c38106c24bb407f9200a78f4d2c9c586f2a78b016c95b53a584b609542d192f780b606e296ece050be217d46fb86cf27c9) (q (ReplayFast.packedGroup 6 0xddc0828d90a71f088c10f938d80764b6a9b5c0190016027a9b2c03b00720b02997cf971e4e03047fe51519f0e4cbc7f645fb8bf217ea011c02322a14d8e8058fab01823ce272ec1591cb94c6e007800501414c3600d800d01391e9629483a302c919661c286590a1a1b92030c3a30f49008e01183a700c20e1413e814e8adf103c2b747498e923702979c5570b3e4f2c01052d187fa110a801c391077d201e2bb8573058d020605693ea80c34544030827d00450186968900300c20a6c040832d02722ef41388cc9100e3c72968c32920054b0e4ab86ff13914ade0c4818704ad493e865905904023e1a8fad35105b50a3612d828d04ad478605b93b8a3ab0b046cb819ca007400c8a84525873a149433786ea9c770a3c32886431c75469636891f4a323382c0328254a007008c7f5c37923213f9e1cd8eb09d5b1b3c9614e0b84b609542d181b897b70e143c6424f97b6093a46ad16911a93176a269453018203247c548d58a2205149af93410b820292011cc5d00c23ab40138023010205bc18f88d498bb31747568061004e008c0408c15063e320c0d2839900c22ef40f38adb0f7a3fac3b68e0a9d5b0ca40114e058212500269dc6310e1d093e694824f19912f6e5ed8d3a91ab30545de8b5b1906079c055839f034a235262ec0231c0a1b9c030829b0652020418f813918ba30546648c83050250940a14e698c4245c432d4e0580460ca40408e049317262c4c780209cbb365c98682c09c670ec49b54d97858216041624023804602040118cb29a7739a46654bdb8dfe5072013d38d004e30525a7ccb315cb1c5c681495997d61bfc5f649558d4e3ffa1a0c75b06811dd6161857d27f9164640d86ea8a3f4c6c06a402382f2008c576402784da099c5de4023804e0e1401187bd0dbe1734612877506e6024c13381e715ca134e7568208804f2bb492780268507079c1014027827e008c030829b09a6332460a8bbd0d8e0dd42828e3f0126099c0f387470e9a1da4101818d058e0a0c1618343004e331c37d8590804f38fc3a3876d03ce099c4ac89550252009c8de8c831996135633d82fe85070a0c14787870732320a257c51f0f6a1f1c23084d5095d134e1bc802300c2134c1d5811104c205d405d91e11b2e34ec71981e7256e2f6c1479149169e4f1c8014e3380c2469458f8e3323bd34ee0118061187e2e5ca158d3b16661d1c1479149256e387e19d8eb09b2f478409f802300c24754141828f1a762d3c9e38399034a365c49c8e1f06e6079c3c38bda9c3f2c7c29393d0927316ec36244d386f2387c49c817509a52f6e049837300c21d1c3b28bdb26c5134e01180611fce39741b9826703ce4adc141828f09a54ade049837300c20b0c162818d04362f6a72ec06117d62fa437d8bec9273387c1bc802300c205d4a1391d51fce0a0c1478e5d06e6079c269d2b71a5224e45c184d30e8d4ade1b9813f0d921e1c3a38e3f1a0539767f391a517da3974719c7550e7238ca70fc06102ea387a8eac2c3058a03fc96886c48047008c8a846ef8e062fa22c8c6ef195a02bc2c851bd874202bc9c741258a6604940b651af8b4a1a4a011c175004534d61cc83a11945008e01186590eea34d46124feb8e8e2b9271bc39f22921db40b3823f0a2a500a69acb6d15da2b94698d40f0e8d134e8a484d31b4e328a572cdbd19e11dd60308bd2856b169c349421b9d5a080a08bc1d9212d04163a8810482230eac1e5402382ea008c1bc8117051e0e94160821b022204a41478e2d28320bfa10dc02306f2045c14782c102060e9403086cd026604a471682ff0d161a1433d81b70cb6003c2a5857303ea34c41b0411180c2086c08b83a5056a3f9c08891e100460de414782c10206509c09981291c5a0bfc0d181870e4e169c31081b7002a3fac5728d350eea310432d8e310d661b4471b861295cb119c3088ae51ab211027f5ceeb1fda075c7e94fe7873e0e845c142b580c2387a08bc21b00460184a13811707564f1c8f080bb1a760ad45a741178176045a3bac5e704822db43ba8d050eb6369a572c0d901b601bc5e4809315c931062bc85730c2519fe7848ef903b23c3a08bc21b00460184a1391e1022e515415a81b5036616749c580651d82152409d855502061b0c32d42b5834a19fc7ed8fdd1fa23d3c774831303b204b47f28fc30c1a0b547f38feb04021acc5f4421b82ea01840118379056a086c14782c101fe027400781291c5a4adc17f421b856a023c0118061284e478462093c7017634ec5a791af200619fc12e91df043650cc5c051af8eb21cdc33f80d4a00747540d283131fb934ee61f8c07166650ac1cd8e9c9883008c8f08061011e509c08b94550732044406a8d3b000e001405a8c409a77023c0309427022e51541cc811101aa487c04e800f188306cc33fc1a51fba075c7e841118e66452433f81111a5119fe39a87390e664524a188da71271045e6038c41073a045a15ac0610046509c1bc834d071e0eac1d282c101fe487c04e800f0366478408b8061074a0eaca2a83c30252510208bcc3f18822ccca15923f0f49008e0ba80610b020afc0ce8007000a00d401d943f001a0ad46ef8185016a008c08b91e10cfe34ec0db85a30d161bca69dc2fd0d0a3a6c32d85ef23ae139426d849c822f008c2c08061033a001c00280b5057e00d401d943f056a) (ReplayFast.packedGroup 6 0x46cc1f687130afe0b1aa9bcf1b0396424aa9ac5730aee0b0aa6ed4dd149954ce0e381e1217132fe27e84fb197d54c681d90fd05b24282a97ca19145a099452b552d89fe13ec57447a980861ea29f2c38127c922c645e87011161424682e909503823c72784d0912a5a07240ef8f08aa5b424478781c51e554f262a693c8aa5717741fa5529aa523c340de8efeaa53074c0e39050aa4f0fc40058564aa4b5494413826510495496139826d117d253e72a894eaa4715442af85e4a5ab15f498b429185224b526c4c5491b11289650d8e55144954869b2809eaa3f13f427f8af0aa3b27bc13794e8aa370d349025519800e001405a51fd870247f2a8bc47d0d061312a8ac4fd09fe13ec57c407180e20fd2a89d117224e106c79c55118af60fb28b2c57b22c9539e1a6834305915396a7394e4aa1f25ac012550d804a13daa85c05d2a1300d403b52ab8ea60592836c09315153a7e01a84b2856f0adc74f50538d9a0a3c955467fa0a6542483681c303b619faa84d05303c6073433f506d9dfa073c8275053a0a641b40df81d70cfd41b685181c11e55414e836905303963c02a83d5072a12070c0ed8f0caa133bfc0e79050aa0f420479f81c1217154162bf865a8f530e0401e80410f512c56a768b14aa070d541a382c89b2b0e040ca8573043e36541aa81350591425ea81908f212e078c7835503aa063c7c0e68f14aa07073c0e590c8aa030a4407b80e6a9ff046c26154fd8aee4a6aa7dc4fd16e153e61338c12971f53d45c754f788de336aa6ac0c701963ce258acb151652099c4fb4b8fa9aa2e3c1388a1ca17708c411690baa9eb09d4a6e50df846e437aa79c5550a92196a02fc05f00ae04eaa78c06f01b553bea78827529dd53c64f8826913ed53be1358b28a9db53b4587826d13dd53b6132827313e153ae7c6820120b953a658a827113ed539e18d830f16a153965ae83131691538e2378c1ca67b0e6499e54e189fa13ec67a54df858a1884a0bcd97282d5376134826f140d536e1b3836b142d536628b84aaa9af15842ab8696a9ab09ac1318a0ca9a7500491f8e54a9a30044002810682c30e7c0a08160a77319049dc54cf8ac2153c33054498a1a5122a66c397072a2e0a072c14701ca05b2032c06509855176271945d008d4f2e28691dd0dc108ce31c93ca82c345243bf878702c208cc16d54cb850a5242a21c30928863f9a122c2f10489531e0a294c6a99346eca5a54c78a224a2aa50c5810cb94e26a50938918ed528631b94a09bd7143c6f5424d849a1fa2808cfff0d5a404290cd2191ffd5306a4294c10ac903960728360a8eb51d463b48d58a1e1272179c3b7028a1b341c588d481cb0bcc072540f8722503a95ec0072579531609c91e8a2b7001c00280b68533067c008854d0531189e8ad862709ed1a6634c86f4a9870c5418c8cc6a983089c00d80b49fbb3f747ea81c3200152fe14c83608bc7178ca5ec6490dbd52ee994936d0db952e67bc8ed7039e3e3a9a8c39b06160a149a854b786460f2a072c0e5296b18a414c54b38cce52c614294af87364d42a56c50d23014cb61b7850326593ae60d283131d724cf2a55c13f02822a3aa54c50d09350a7e2bc866282af194c97240ef827e03bc14f8156a94f0e9c13c9480a94b04e43614f3b83863ceaa51c0ab1b5d369e1d08da6a94318d4638549fa6524db436f549d86fe51c61d29470a9370a149e5549986fe36ca157c365055d2e961b283671749525e33386baa92b19cc23e84c0a92719cc33e9358845708ac16d51f18b4a47c2a48c1e706da1c5236cc3710db1523e2aa84c8854304cc0ae42058ece1c541508204a7cf0e249f3548d861246528f0c01900264782a45c38906c152260968d5ca81f0c24a0753cb86de4f2ca005487a47e5082a42c019002602d2045c08b0891520e33c9238a71318e4688517986de50048bc93888c5718ac23f8298a9030cbc1e5546d8bc24e3c36f546ba8d6315ca368c4aa8d75204a36946aa903331c1868c82a8ff0a5c17e42ad850a0ab2a3ec6ff170151ee14c9479802e002404f54778b9a18bc36c515d850a0c248ae547586123282a39c6810d854b0e96189c2a8e30c941e54db38a1a36ca9e5c0f1279551be05c816ca8db0c241888c74a8d70c5c64f546987220e5c6515443a292510a9bdd37b0ef1519e00c800b0139518ea3186eaa8cb0d1c14654638bce097aa30c1191ab9517e3108692a8bb17349c1545b8a1a1b82a2cc37f0dc1515632486dca8a703c431c82aea89b166c2b2544b8c961b12a24c64b0db94af600280b8824b0ebc092429f85460a7c95e820281df0db407754458c424eac34954438f2a3702748c5e70c291c6e7488c56867f0c24651429d872237020fcc1f90f0d03be3a3874d0f0e1da419f829d040503ae07580ef0e3551060f49167287f087ca19c03b1bcd50c614b92858c82481219dc2432509090601a819e847b090419d823ca4b71a04090925aa85b15dc110542b8c1a1b0aa13c62f0d7d503ea0787a0a71303c49c454258b3a4d4aa0ed33d281f1e641df54038c9e1b12a00c36f0a0603c40a94e55873639529fec5490cb94fae39c8152a597010c96542ab8e961df415553518216148c16f935102c945761df915d05594f862b9865ca7a34f44625831519054f46185830f18ad4f2e8bc82aea773193c2b241058a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x38526cec6cf0d964c147fc865a8997089c6e686110c1601b4265859d0b3216c46e78e3d288e39146ce95bd1c85373e2cc859d038e077470e8e251c0e3674ade8e22899715dc3d586d10d9e0d2c1a986cb0d9a06142b285bd099625ec4bf9433065a0f2c37f89429b9b15dc30282270f561b4436786cb030a1844720860b1d8e071c0ee8e211cbe167491885651d961b544bd44cb8aee1b441ae86cf069606142b2860b001a088c0ce42279aa615dc1fb86d106ba1b3c1a584e906a60d6427780350872181474f807700b23eec12f82270c2216642d884cb060a04e41e58dcd1c063914ada8e288f57103cae387ab236656ca6cec6e90d961b3434f86d50b6234aa3d5d5c7006a1eac6f392cb1b3a56c47454d9dab8e1eac96580351bce36742098ea69b3b56c473a47abab8e103c3d591b32b911eae1a9950900ae13a402c816d00b60054ae386d106ba1b3c1ac81851b3a36947078dd30f563a2c2bb86110aca09547178599045a0c1474a82d9143602b459347abaa12571c02d8e0f039a1eaa6ced50900b636743d581cd1c291eaeae3840f09c213bcad88e5325ea473c3d54d9daa12015c6ce86110c1236c422c8ebe9b3b54241a9805709d2016402d95c706ba13bc12a95d32baa16642cb84cb0272373472084591b3937361a98359060a575c6e681c51b9d575eaeb8d99038a3682aebd5d71c0e389471084a905aa08c460255d788b2071472f55d59c7204e470c81c51cad574ea8480150da21b3c0c285650aee3a9aa84c40f2a1157267388e8508223a62ae3c40f2b8e542cae455d1ab7606142c186332b9f3864ae6c1c71c71571eae695bb2b8e39d420791b2ab9b571c20781cf2366465c70455cba3e23ada73ec69d0d521a8472395bd1cf95726ae3840f23663522ae3d5c30842103ca858d52ab8b35040e48d42ab873a9caddc1850aee5132ab5c6092b7549c623385a900d249c2319c6d10d9e0f5cab545d18fee18cc2e851af8d9e1b348d755c188260f92adec6cf0d9656f2adfce930d423a52adec2bb294156ee368835d06a61b342d0931104aa17f2a26c6d10d9e0f5ca2655b98076085490a4e7f8da213cc1af84e909c239fc73383d723e112660218498ab6f073470e55b585a61b2c36686a7190a329437f8ca6ab67354c74284151ce1398635886a51cc156c674284131ce156b63548e52ab571b44367818507aa160c2b24f8f8b1616347074de98c0a37a40518fb09bd337a40518edf2b56028cad68f8eab5f3e942098f9eab5b028c0e48f80ab5711cc0518f8f1f7607547b855a983fa3dc27ddc05b2a113e3e3048f8c9bd3028c30286091bd23eec7c781cf1ef13efe00283ee9f77078430280a31bd2071c7c14fa18afe56326f4c0a30c0a18043048473232e2004ad48fbb1eb23e3c7d380c703a607747b98f9b236637a47d08fbf082a1b549548a5cab5307847c655a78656469aad2c6b32439568e15c866482c30e541b28285077e05843ca45918a520e848ef85ed0eb616423c6c3850a121e329c6c2bb27190d5e1ab835105f556861688908a4e749cc4ab51fb842a377a0c8c59523f500be017819096cf05dc5b3559f87f23cdaacec7390fcd5656aca90f6a4cf0d0c1a292670fda0beaacdc1bf1e15429607484a0a0df105483a50558a564cfa796c507252e126a781d0551e063cb40df8f10a0ab41bc0eb81cb20a941be83781c12149566602d81b6ab2f1fb43409260ab2b1b5487d52dd86f64b72ac9cf410daa3d12ac8c7b90a71563e1bf86deab1b141c8a7558b865e24e2ac4c7e7247e0592ac3c28f063e4b92ac2c669225d560e1da86f2ab03166c202557f86de054a985c1b503661524985540d8332066c002854903714fd6190940c857b09fc15e5175864245d22f1c3890bc5494e1cd9252a56f13f49fa520f86b6011c2e6834904451cb61cc872c81074adc0414dcb86da372a1cec39d241d54a61ce8bfea12354a4848557d872e0e4c1c88c0caaf7551ca8995799e62107479f50df85861d8416050bba1763f8c807822f1fe542ee85d90df212955de1b98154a4bf048492f557586860bfa038ce1b00e21112941c5a50d3535b61968d6ca127061c941429181ee0a4278dcf1b0382424aab9c51b0a3a145c5be55718afe0fd2512ca2513e10a2e055828a9dbb317406380c301963b72ab7c221032a16f2767c0d301a23b3aab6c00f000a0272ab5c5a90ac955a6ab490d8a5834b04ab2d5651de203347ab54d585f21302877c1db038242da0f9c1f30b953c96a6a956901a63bc2791cf2308263c92875d0eb082a43ba3d4c7a907dd55a6a6a900aaacf551caa4cf312a923cfaa99d5331e7e0724786440b8a92102aab2c0c3018e3b7aab1c2671785558613682731739557e1378275143155761a683430585556e00b8009014155660de81d31e151fae1c0821f0fd6088aaabc5110dc955564128263104d51468f482b71c72350c9b2c1cf1c05351e6a39450a667027c0c9933326c9550ea949542aaa713fc4f3555188424412aa7c5e10cb1553627f87d89a8f351c0ee81e11cad425e9b5821c9e133c2484b554b86d20552aa3d5472216105488e554988263cdaaa3c41b0842440aaa2c4fb195d547627d8c20a9d353a413a951caa87431c78e81d720b955062be85e4852311fc148553f84da2e42a9ec4fb14c154ee0908e2caa73) (ReplayFast.packedGroup 6 0x18c49534001879a16242b385bf0f56121c6e281371ca61abc6f887f122fe174400091ec80fb3a9c01a80590bce1734233819d25e200d40ce81f70ace00a43d5818500fa39fc73e8df10fe6175203ec035033a07dc27483d7030a138436884f306be47c42c4856700b21eac2ea87fb0fee46c43f892a1254e374c6c6405980523a6403e822700b234dc7454059ab76353421c860500b23a3a113c07d1d32089c01487ab0da21b3c27086cb09de061415c8e671d160f342b585770b264bac3e88dbf09463a4c1f284870f46187c23885648c3f161c2cb85990b3a3a3c74a8e0f0b7e187c0c1870e8b2700a4726861103ba38ba15cd5c300fb0ae474c863d0b5600a403e85931d1e39340ef8b2a8b27164c6af86091a8d01f669985931abe18246a1807d0eed34ce0148e848c7b00a431e8e8496571824717463d85723a6431e8eaf0c1201f4332c1e126c918f615c8e990c7a18240f18e5e8c7b01b4265c5ab1a8d0ae674c863d05722cac6a981e31ca50ae615c8b2b0b12089c2b387ab09961fc48bf86650fa201f46b98d491ac236b41f28d331aca34e26b9c7d122fe089c2b387ab039e38247118dad07ca35bc6dd8d65842a568a3e8c6cf0d961f42332cd4300fa4d92265c2270ace1eac2d7869d2b7a132c3558d611d9a073c91b8e2289971a74ade85ab09950ae65958589044e159c01487ab1cce38bc6a68d65057245fc3f881cf0b5e383c34e92372b7a56fa15cc7ab1b5a35f410a938d0cca3a4c15c83e51b7d35960f18e4c965700a42c98e8480b300d42f387ab06ba13a41a98fbb096601dc7078da504be016411b8a1f02da02b4595407d89d213bc03e463d9d32089c2d585cd04c23a42113c0290f56089c7338e8d0afa183c717860b1d1635946a68035033e0a6c0ef81c91c9a383c93a91cf05723a54749863d1b7d35963058e8b0c1e07847174227830a56ec1138ebb0afa183c3198e391c32071c69bc5931aad1e3e8cb956a844f089c3078eaa844f06143c786330afa465c21782268f1f1ddc70181cf0b263b2a3bbc1c903c235042c9c42f2a1502f636886cb2a8100a605e80291d3111c636a89ae817b1eac36886cf030a39ac05e85770323165c2b286cb0d9a39d205ece6b017a064403f82171b0e11446b2802907ee2004238803b0b26380c0f0923d1a81164e01d802907ee073c0e4923d1a8511c66b981c91add064605e8e6b00520fdc36886cd0c3a11c40c884510b2656e46b781cf24de34ca2c9cd99039e073469b81391b4106466c3803b042a48542288db0817b00a405e861d03223a9a2b6c69d09961a9cade8e5683231b343688e6b08e2368c22887ab25421ddc3d1917f23de1fc40c844718492168c2fe41918d3a1eac36786cd257206442538471266e3982238d2b9039e1a746d185690b1600a41fb87ab2b7a11c493785931ac111c63558db8817b368c228802b1cd61eac2be8217017a1ddc71c80d108e236c44008e1888e3368c3d584e10d961b3427781c7038a355c72b91cf1d3e15b476184a31b920f8c24387a719ee33d43c786fd08e11dde2c585690eed02f610b857d1cd63fe495c80bd039e573205ed2b91c86072405e8d56a5731a7470c86ab0d62388cade8e06817b1a743d581c9038a395c8e78e9f1d86132c6e480bd1d89390e71c8e031a8607343558e29239e390a7fcc6cf0d961b3472c89a10df6266a73ac9711342266c2dd86fb132939ae2278eae9c8f015c01a920902de480a6d1c0291cd63fe473a8da31cee17fc7234da3805239ac6d18e47889e39ea6d1cda30b9a3fe473a85770da20d74367834b030a165c2b2800d033a4c3c7fc8e750aee20047048e631c56071c0e28e469b4700a473584511b45085e36886cb0afa085c2f2526f806a48f602b8d2c9ff300a4735844f08a239ec6d188011c1207340e78e479c8e04e46a44eb79d5601fc6c0456d8ad215b47614dcd8b7610ea6d6c02b07c536762dd92b89a7716046ce47d18b024c1415d8ff90cc5089e6ad81e11c7900a601482271b9a394c75b81e3039a077c6a98e151c6a169c94992771d5e11646d647cb8f9614e205ece750ada48dc70c80550b2a060c1e784e10d961b3427780e9090e0f9425187a3017a47bc3e881910b3e129c75f8695059a06ac2f685e91a2a34ec68b52378d9e1b342d382ed0d251f4636786cd0d221a4c25382ed03223862113c029044e3a9c75b858b24de3acc7388ea70f561f4491b8dc5247a354a937c6b52b7948f615c9321039e078470a8e3504f649ba91bce710f56473c75987d10fdf04dc6e247d18ad20f948bf87f10b271aac2d740298b26089c3d58ea71ce215a40148dd90fa21ec43fa9236805339c41138ea70fde48f46a980290ad21eac0e781e11c2a38d41f191c30c1e18248bf85491d563abc3f88dd31be11fbe2c9822707ee1eac7388ea71ca656b42b481cd0b5e38543f791ef0fa23764a1481e31f76354a91ece710ad2164c3d591cf1d661a842d787f10fde45fc8f795c10fa237140958dd89d97356c3078d429d3f00fc9744dd38d3a1a846ce8eb29b9f396c0f18d5a9b9b089c75344cb8d4a1a7c76142278996089c2bb87ab0c2237342dd8d9d1c6a39c47598dcf1b8a4bac0ee8e529b9f0f943d191ef0fa237640e381dd1c2a48f47294dcd899616ec2778611044e0fdc36784e90d9a3adc3f18e35038e)) (q (ReplayFast.packedGroup 6 0xf942a7801f001a0f541ec8f3107be182c308860526be366c7a08f1d1e86067c083856b0b7e3bfc77a81fd0ba61ff438e802f03a20aa479486b91e890f6632583d886bf0d7c1eb84370946270427989cb021a132a279c35f086e128c4e089c707ca0f7c30586052b263d0c35986e91e8d128e1af8437138e0f5c38486fb12b6272c25184cbab3e26d2251c3e50a62475c30283de886f103c2ab854f086e12162de83de886f0f5c4cd86fd086e1214acf89bc890b0f5c1f2801b1e6e0f7c30586052b263d0c35984c702d211647784437886e0eac1f283df0c161814ac984718d661bca21bc3d70dfa1c2c4b4810d2b3e254a219c37902210f7e1eb83d52a910f661ea83db29510436298810c86bf0f541eb95b307be0f941ec83db06bd0f961eb83d507ca3cc479b84111e710f961eb83d507ca106420f910287cb0f5c1ea9105082a445a1efc3d707aa4f7c6a8435f8a7a14ec27b42eb88423cd215dc31f2a750ae613d92d6844f0de4ad341df815a0182086c3d707b604320c8c3d707b622a408688bc826f212c011891c823b438c2549034817f4a8420e92b080fb04742de4059893a4d3424f402b8a125162014c5a50fa5000600080291d310006015800125960aec7298059236501ee67586fd19d1016621a84331aa6078c753402b8002160c27084ef00fa000497f800125960d2c1ac92e48053000402c802900f600ac09b91b3017e10ac746844f1d8d04de2d584670c3500ae015805900f60004ad585a3026e077c05f819083bf38740e68e5a8057077c01480010b06138427791cf0055085e215923283bf4bfc00041919c52073470141378392077c7034059805200042c184e109de01648e7807d9d3e127c97f40598052000402c843700f63aec05f8e3900fa3a2c2c183d50da21b3c72b81c51c3247dc2278ebe80b346cc000402980b200a40008583030a04dc0c88d4d2b7618ccae28d56832304dc01480010322574471781dd1c9906462658137805201ec0008583030a02fc7468e5b2b7618ccadb8eba805301ec00095ab005202fc6ad80591cb6373c0e58ebb0b3a387202cc00100b24bfa014c4670da200041ea86cf0b0600a48fb95ab0b3a186a014c0012b5600a409b8e390b2e113c7204137800256ac014813707ee119c0c88597088646ca0c8c1c7089e388209bcd570b2e04da014c5ab00024b2c01495c480fb0004215950a80f701ec00095ab236601f421b95bb0b2e353409bc44f1abd01f623380010b9a56ac03e859f0c2502f6261869480fb000423392ff00b24b2c27484e10d8214fc03e8e610ada3b1203ecd0108da299a03dc5cd08ce0004ad592cb0b06377c1ea86d109e60d7c27484e10d9a0614036807b236647ec13f85b325fe110c02c863323e21b0403e80cf14ce29ac03fc703149901f66c38d6f039a35da03dc467000256ac03d95bb0b42185a03dc0012b5601ec2cb859d00fa113c71781c71c1d01f672081c71c41016600085830086138427787d480573a7c24f402980da0d741af83531a8e0784a2840019a6600a4add800100da49c402c4029800234ccadd80290cca573a014c0291a6656ec000802b1c3201f40e58e570fa23b0c36586d514d101f669995bb0002016406480cf1b6256e46c3402b8002073c70a4029800201b469995bb00b2119c2228d332b76000401482171d76073c8cb8e1c805300a469995bb0002061471c8e3d039e15f43198e02805334ccadd83d700021b3c0c281e1038e3aec70c80bd0b524d62000c05900521eac1ae834b030a00042bb95bb1a9a4c64015807d044604dc7478e4700fd04de36886cf032101f601495bb0aee1eac36886cf0d961b340c285ff1d1e39d42b285990b66363c74a402b800200a4add8d4d263207dc73385770f56085c7318e8d1afa15ac6d687a70ff217543038e8e80030164233802900023534745803500fa35f4696802900563a3402d8e0f1f1e04da03ec07d006a01642338215263634b209bc0590052399c3d592a122fe07343f88e4d254e1f443558e9280ff114c6d2407d80520164745802b00f7119c30e402b8052399c2b480590f5601fc10b80bd1afa38bc0fb802b25421e9c8bf87310fe201ec6d2807d10023a3c2c485af03be39343e892752b7d01f60e48e0e80030614000813700fa356c2be82170c66571203ec05908ce017415c83df1d8e168403e8e3d039238740ef8e5b044e3b248cc407d85720bac1ef8ec70ad20174402807d1c390f7e1eb86d10d9e06142be82170c6615942d08e4103923882175c3d70da21b3c0c28e771cf615f42d085648573061415c8e770afa085c3198e2b0392382215cc58900b21eac2b482b90b5e1fc48bf92a109e613a427084ef1d6d0ae634e8d3b07ae1b44279835f09d213840c28eab1d6615f435095ca826f00041eb80590da20d743678353030a3aec03f857d042e361c31985651c7238642d080d11d7e095c1178a20800300046a98ea71ce2017409b82b9100a3aba15cc13700ba16a48c682271c6a077c729422789d213bc1758484826f04dc7108139039a397a09bc5671c2a01f62c681cd030a1b3c36883d70b4215942c080590f5601f48f6917f0fe216bc3558eb280fb00b43f78e528003354c738807d0b023a9c27784e1093601641e685890ace16fc3d586cb1d6600041ef898119ea1e8c8bf870f0fe2) (q (ReplayFast.packedGroup 6 0x20e42e8483f91c61c0446c483982fa36744c7807d132a1c044d0482b826e266a411c35d10711c7638e882b015a223238ec0b3015e208a387d07f2ab23c6a0dbc1b70e391a860e981bd03aa3c3a30fd04f20b2071c77e42b7a11e070c86441b7856e25ec490807d0e0a06dc4a142b78e1e257c13e861f107e25ec490854f001a006c365817906fe027c8d382b7065e0ca438081a10d4241fa15bc27d074e153c006837b03d2469c10e82b7033d20fe4bd89210e0220fc6ce8994907f20fc237897092f701f44d0497384e23e2a3fec3790ff9248603e8921129225a638289a092bf01f42ae85570bf9250e4a189690e02257a4a1c7050e1a2752490c07d0aba155c2fe870f0c024e0c286837f2b1e469c1978329299d1c3e4cd807d0e1d235619791a6918309c40c78f6a915325ec37e897e913b2274380870713b522764ea86fd13a1221e3ff86f490af146429c4847815a553241cc001043d1f461bf83ca8c7b1c8c0b344a384f2128a318c379136907d60fa94be89ab5644a0043db82164fc2150c41b1e5d043619384d480fb01f4318810d0c7a14641508847115211b40568395005e25cc1ed88d48c7b18c403e83bb0a6e005400d8d83017205bc91788d50ba10f6e03683d584ea36ba150c07d07aa0e54318801b002a02dc28b83bb0a6e05fc1ed81370fa20a844d7863d10ae3ac427d89bc8fa314dc41c88d508da02b41ebc47520150f5603e8631077614dc0bf83d5005e22721eac3d707aa04dc2dd8441054222da318c8870c624d7c2f0838b0a22003400d80a102ba03ec3e846318c6201f2430c3b510c1225e1c4891d0bc252b4a67488780fa0eec29b817f262a271c08d811929ad1b061db825c8d4324840c788d888671c843ef8538836f0f5c1ea802f1b9a250a03ec4330aae153c00a800d003620fc4e580b7129201f43508b2b036e223413580af1fe23f6c0d28897063a067c7e98d45038601dc21c8ff48d43098413f827d110e2234057954d0d8101f628c801b002a02dc2ab854f001a01f413f827d033a06dc13e827f04c202b469780db1b5e1cd41cf873911824e9c3504d2f80da34bc7f083c90c2219fa697c1c1039e41fc3088fd89a5b070483f407d802a006c05b80ad002a01f4595c3ab0bee35e44308259248627061a3811080fb155c2a783d7002a0f540db8b2b02220cbc09c8323138201f46a74b2b8aae00540db854f001a0dec1e2819d16563f4c7f681bf1fb52cae138826b1181272e0ba8948938f005400d8535076e360ca3749c18756475c379853129ad20e601788d5107126f63a98538936b0cac1e5443388da20fa18ec31d086521d627f887493030e7ca514975a2920a2a42ec70110b9256e00092cc92a70ebc08c92e287b703f41ed491d8712178436f491587124ce2487c393077d23ce0c7826f20b11f466ed94cf01fa1f42150c00d003614441c5935f0bc2028415048efa8021f163e2848c91ab16ec70d47fb8ff643ac79548cf8f2e3702464c265117b079c451c0b326dd21be28688678bc24e0a430c5f704b5212e2f08dfa906b0eac12e43db87aa0f6c46a4805871605723fec31d257d135614783b109a91fee791841b0842439a3fcc285061a19b4a5747f78cd60c4c0d290a88fe7419482b81c71e091fc61b2831504ea457a3f7c4a920911f5629994fe8fa30f541ed850d09391eae147831d0f4f0e9417d47778b76187231ec46d10ad04de31e813712911cc609c8938826f04dc38ec593131d064630480a4826f05d4387813703220cbc38e810d1046211c2dd86c30cce19ec9a888348e3b05d43878191026e0a6c369854f07ae00542b083d507b6006c39885bb2b16110433180b702661c7424e80af09b64e5c4464731803605d400a80b70e1e02b438ec3ab0a9e003409b829b0322067c19786d30aae0f5c00a856107aa0f6c2dd958b088210ec3618663026619ec24e81b909b6466c304860125ba50bc13888ce8e1f1bf44d0419182f2164c017897509fa0cbc00a801b10de1bf44bf819106f623240ba8839016e4c3444e80ad01263d5a0c8c1750222469c44e826104fe23bc05988390e1e232209bc63d0b2600bc09b89751286243c27e832f06f2064443786fd12fe0444ad3826104fe23bc41c88c9015e1c3e23687d8832300bc31e813702f2250a09bc63d1292164c09b83d507ae16ec21d846703211b060bc88608d4305e44334191865e1a848d3817503221f6c8a488a323be23ca350c3791229064627e81910a7119963298e488c7b164c385898e8323145428d851d0a2e0642319c3b127e918c6386870b13a1164e2c9817d1291164e2e885930b7626542e884730c6216fc384899a8c6317442c985bb13421c0c4ca461f802a003469745d584f245ea2c9c5930ba1174e29584c08ba300bc4b845bf8a1245b22c9c3d707aa11cc21d458d8cc61b122b6c1d5037a42e208ec11d21a913ce29584c28997435c82d82011f11128e1d391f2890b142421bc52b0a7d00be017840f002a003403b43e5882643421efc1fb1f6500be1eb83d507ca00bcaa3861107be12140e98436890b0f941ea83d7005e551c2a785570c220f7c9ef95b3002a00349668485082a071c858448587aa071c8554437805e0f5c1ea906f20ed0f7e01783d707aa0f66868841521a90d7e29884f6805f00bc20785570a9e1212017c35f0da6) (ReplayFast.packedGroup 6 0x45a472c8e6782ea374272bc187030a41fc7bf8f971eca395c7af4e59aa463962730c187030a47a272fcf6b1ef206fc7c34e5b830e061438780cf1e2a3bec0df8f069cb3061c0c2906121320f140df90ca9caf0a8cad04e4d8016004c00c81451c9302740124e47937e246c31b89c29c870ea41bf91689c83074c0de8f129c6b0fc424e40ed86f6002c0c48185003209fc07641618a56141c23c914f0d6a131209ec17d122204f40b0896110a605dc45983950fe105860b0894504ea1bfc42c8df704d2209a0b0c1611289210e33794ae82c31b1c4888e3502f605dc40f88210dfe21642968d37272e20c44138285061205848bc81090216210470d88429c7b05ec43f4e359c7a0e5471a4e3d82ee227a71ac91106e20c548af4e2f88e64cea3d3c18703161e9a715c6ff10b138a61ca8397117102e600980191b0602e2711c28522f135a6283853e930f0fe44c3413d82f604f26b3c4730a7d04f60bb889f107605dc09e8931072a4d3c4a58dc11195252e1ca93cc926305f44a2492ba05641da09ec911027a05f418a8898827b2444714817d027a34dc12e892b12960c241ca8e22925716fc69b817d060e1d5439c89312892182ca25413d9c5224449a7813c8f4b359c1518d68827b38ac0be8187031238bc71a8529074638f443688c712560dbc049813d0e8e452440a87a500c2369c16a80a728c623aa71ece3506ca0c24462886b012604f471dc7472292077a09ec307001624c40a880e9027938d64b28309128138c61858315125538be0058019013a38ac1838509030e004c0c582fb05fa04b471786b30dba182c30680b718b938be1838e1c9c5705f418a88369c530d0c6d9838f122221c44c1883b129f3a74a00494b929e24aa498c94b061221aca008930929721b4a00894a9c473ac441844a582421292710c64b229d04f628494490c961284362849f027a4a5a70ec187030a19fa70dc5312905386637e891a9c1f062c0c2893b26e22422425c27b109538260a286cb071645a2703c88f015623926fdc8d7118618dc46d4df78a5a4e5a6f8c70311bd374e1a182fa9ba309c413a826b118e22fc1d391e09b9f21ec04988d69b9b37244b0870712b93726385870d1399371633b8671115251226dfc309296136ee2eb8dbb2336136c2739181068e172a6ddc343069e46046dcc4df0b9536c64a491c09b5f1a246a94dad8612526a6d2c315077d368e2fb86f89b3b166c9344c5d98ba3b747678eef019a3d526c7c02314b536360118a74813f003c002809e8f3f042c186866d07361e7a332c665236635b20d6c28f0359361e147831f058935f636385010f1135ce758846d248935c6136941e9acb15cc8c24d619a721bd26afc6890d061592102c2050db1356e28e828a89a7024c26993a6891b11dc29c926d0919355e074959c9aa714c4378404b8a1214ac29f94490c965634998933f0082012a3e2c7c502a535361c286e09a9314b428486f51a72466a477c50301e223ba6a3c5990c5215926a1c2d505a242726a0d03905a640b269ec07500e6008269dc6e109b6138c37a91691285176e1c493e70bc646042ed85649a73167c8c085c110f934de33d8dc29a67018c2034d2f8b8216842b24b2ba3d6123c33149db81aa45040aa49d58b761aea4e8cdb328920d141a191cb0de617cc45449cb88ee145c25649c786b21b2c1a580010582198a4dac52b250126be28e92ab0a71268634b90530d21266e01e916507ea15fc37249958b86021c224400d801a549a4c7c00d23f925fe00693ca92f700349dc4971801a524a4b4c00d1c7517ee00685fa92bf00348c542b3801a0aca4a4c00d1d35020e0068082928700346b84921801a3962481c00d26b1238e0068df691b3003471848b7801a3742458c00d277d22a600693b0913b00349d74897801a4802446c00d23ed220e00691dc8dc70034371487d801a47422b2c00d0ac90086006802090eb46a42a9844890bb14c433c86f090a321448078451224121462278453201120fe19091b8905700dc1f740bd89d21b3427791af017920262ce92f68fa300040ea81c91bc11c760ea81bd1c3117460008d3d03fa356a2c9c1bd03a635022b0c0011c0637940e08d428abb166434845578d9e1b34a1c454f8a921a42103c15d093a127c01e934c836f0d541a382c0833b063c1034137826e32e43868d08826f1c043828cb480fb1884a3f400d8b26263c03e8593131e25a400640bf875e046418f92e2801b00344a4402f8a5a1bc200fc569017d006e1d8919a802b0eac3e8400d802a09fc1bd801b003e05e42f0800d112e0ca4999802e801b007c00a85e102f209fc1bd854f001a15040cf920c803f005413f817d131e223400f8175065e01f409b889d13b6199c37e89030b2222da017d2c90795007e00a837b28e206dc2ab83a7280d00560be898f02f221d400a817d131e007c428807d10b9007e00a817502f217440be898f00fa007c43e87011105007e03e88b108ce007c03e883e803f09c4a05401590560dfc1978175234e00bc4b885bb0aae15742b0854f2982005400f800d0036424c0ce88090e3a4a62404c5570aba15842a794c1002a007c006801b2126067438e82b79fba06fc0ec8fe4822f202408b81d103aa06f48514117856e06fc08b489d805e385c454488d80fa227241cc3ab0de504c609884c68ba3)))) (q (q (ReplayFast.packedGroup 6 0x237c482847103f20ca409482c083f3061c1948200837b00341948563004a0eac1d285590d26053c00683a70686062c0c282c1037a07e2100c20105b2350481942d985b2350c8474201a19e350c81c41f9830e06140fc88fd034a413484e908f05aa075c816812b1e0d07e63358313219d06f6012856307560e942ac8693029e0e9c0c381bd04c61fdc46b41bd830e061447e866b062642a40de9072829f003401283a5118a0e941d5894105360d0c0a7869d0656383c49e86fd02fa24da0a7c3a5074e239c131814f074a158c1d585590d2625040c290671276061437d839d0d4a1ba449e8ddd20be17fc831414f874a0e9c4738263030e42541d283a711ce098c1a1818b030a07040df83c1058204cc78a400d804a0e9c1d285510ac60614006814f0da607e432e8201118a24244738263031e4192100c025074e0eac1be89270402237a1bec5510ac6053c36981f90cba00941d583a50ab21a4c00683a7030a0df445f88e511fa063c335908c86fb15442b186d30cba061c0d2909b2186098c33588d683f3053c01283ab027a0f142b08025074e0eac0fc8201124d07e60a7813d004a0e9c1be8561027a053c0fc8e188ac304f40a78025074a0eac4a086fd126d11c6133885886fb1bf447c414f804a0ea40a783a71112221444781e706da0e94449838f050a0eac45c86c9104205f40bc88ab10be04fc3a793a6829f00941d383a50756053c49388df1282080648281f9830e061413181a5031e41320a7c025074e004c00c83a9016a05041d2838f03f2053c0be817908e20e741008da7109a1c044244201850a1b243aa94910401053e0a081f9004a0e9c0098019075202d41d2800b02f20274238814f118a20c41be886a88e3002c00c809d118620b4434837d84ce02aca1e414f8d920504012838f050a053c3aa8da710a62094a4c837d1081053e01283a5071e11c4a489499029d07e601283a700321b241d2838f001600740c288bf11fe2394473882706da0a142b0949902f223d40838865013a36f404980f103f115861d388fd0e0205f447c4471927a236ca658922873b24ec3808936801b00941d383a507560ea41c7839d001a236c4eb8923116624f447f81e70d920db40a082850e2a1d546d38852801b003401283a7074a0eac1c786c708e205042b0892711be2504482837103ce0a1438a87551ab621622b0c6fd001911c6006802507560ea437e88b8801b0e74006813d004a0e9c1d283ab07520e3c46989c9115624dc47c891b1386079c142837102821b243c3874708e205e443b44719c7e21221cec62f001a376c0129499074e0e941d583a9071e053c4ce8911113e260c497837d11e107e63a38f5b03f23d721bec28502820db436481e729221e1c3aa87471b4e500440f414f804a0e9c1d583a911be230c44288bf11a2218ca0087472292369c412400d8c5e00941d5800d0056053c46f820191ae1c04469414f801a00941d583a5074e0ea41c7814f123e274c457893b11fa1b240a0828529221d546d3884c829f18bc01583ab0686053c370850d0e02249c31c89b0829f18bc48d863928b62692006c0251bf6548c1d483ab074a0e9c1c78201029e245c317855f0ab215442b1800d26620df44eb8923116624f447f89b706da050429481e70bda0e72100c9170a0e08020a7c14f08e60806723820108e1053e0a7837d86fa24420a7c9d7139a248c459893d11fe1b241b681410a520a1433581e70f2220746bd86ea804b05f40a780250d9a158410089bf0df627222b0c025029e05f436586cd13ae273438089c288e3275c38089cc84031c1c37e89d2829f053c01286cb0d9a04f410088db078b237c37e88d2840300942388187030a08042e681390ac2164c2e881c71bc10806012814f08e2080435b83c50d961b340c2871d13ae248c374861e8e3b00940a7813d08e2080435b83c50d9a061438e8927031e379413888588e3b061437e86e91236187e0c78df90bfe37f2238c02506960f2a0a7c0250696053a1e2c187030a39146ff81bd1c4908060c38185040238e46f281c31c0508060c381850fa21c746fa402580160624009818b003200941bf8e091c920d82012c2010312004c0c583c50049080623882010fe6236c30f87a711ad1fce0c38185022d1e9e383817d11a508062388e410f4e061c0c28201022d0df631b899084030df41bc94670402187e2dd800b002601da012c361028a519c01242018aa2158c0c2865d0c3e080472d81fd0fe63db272dc5cd030a1fcc9274201830a08040ff90590fe71b5435689cc8c3f187c10081ff20c9187e7bb81fd1f2511c63d38e4106f20f14238861f0aa2158c32e8187030a37ec3f94471878a0df41bc81870016061400c813d0c3e236c4698117013a20947338e590daa1bf472d87f311be1814238461f86fa002c00c8e6b013a187a735c187030a08040ff8e6a8c3f061c0c28e5903fa187c0e28f689cb3061c0c28f791dae07047b54e418312062c7268360922f245c4e689230c7226aa4d3c187030a550a48bc9a7122e18d448f47a7808e45a472c87a68fe71fcc720909b03823c8273ad051039242023d3c379078a20b473a8185104a04b40c787a710620c2c8354e7586f20f144168185030e045c0c48f030bfe095c4128827031e098c735cefb0c3e072c82649a78c6e18ec4d34e59808e) (ReplayFast.packedGroup 6 0xc9c33d85ef0be625ec35f48f59b8a192c4e8489386ca224a444c321111122161be888490ff0e6443f448388da120a478c6cf138d11c61cd847085d7107417548e780024b3a21bc507086d23960c58d46894b0c9c25248df8a1a388246dc37b22ad235e1da8da291a7141c99848d18ae65692435c34f10d5232e00092d2848315dc12048238696208a462c42f24f9230e0008d92917f00046b540ef86e603ba45cc6cb251522ce36594c6915f0e6475c489f8b4e4bca144c3990511224e1c8915c911f0e0c72e4889875a25a2442c147268121fe13490688f5354443d4487b8ae2365243bc365281d08d61cc823482af0cb40ab4871864e51ca435c35d12bd21a62988d5f0de92196298885f86fe0eac42f4863852e18b242fcd6123ad215e133872282270a54089921a909706240c586cd07560d82420c6cb29151fde1da83608fe70e54a468e54855f0c2414282ae84af061c0c482568f4b0e244254749815e02b4444422588da507a00ec01d071206240c285e1044a4d7c9b5401d80160064050801c8907099c057954c80e352140c28d751ac61e94703401d8d961d243fb801d06fe1fcc1e1916909c64e0c307827d290a120a00ec01d0e9201c4140884102fe360c402c805128921063a487f7030e0614420401d80e2002c009801d0032262a420c025026a19fc416c60d26bd2016382899c8fef1d240998025103a04e409987f7025a1b2c402837f078651748b44805830e002c0c581850502486c4028f7b1eda070c7cd86112522181c72b8f95089e3e72402ce31121a0c3c4844749801a17443a4813302722014012881c900b061c0c28e5e8fef062c0c292628e9300342e887f70a221d223fbc00d0ba21fdc40287488fef04d44d345d184ea09c4463407182f601c20dec177113101c6498934f0fee061c0c5807106860e140de882d060e174417e82fb0fee15642b1812d02421a44296919b0b7e18143048e608ba3174449d8309123d20b63fb934f00e20d0c41681bd84c209cc0de88d6905b01c49a783bb0fee20b41408df7133a1c0c4c8482d86864dac3fb85590aa2061c0c28177103e47842de948508e6317409c884080e34d3c9b587f70a121b2c8c0882d22d201c40bb8dd110ae0ec41d6885f0e06267242fd48511fa22bc6e780ab1ea1215e9a7807102ee374442b8307061e0c6c18a8e0e90af4dac9a78071108204e43a4c8710e923962420d34f26d63e1c40ec74910e101c60bb8070829f120499340718a124604307860d0fee0eec9a786e126d615642a880130ac6061400c80710cc210dc2df853f103a13943a480b7231a053c70e8fd71082235c0c7891e90830c6c7cc414f8aa2002c09c8135088638d2038c5092302183c30687f70ab2002c009801d00321ef4a958841027216fc03891a92af6053c4bb4841830e062c0c282c1026619fa416c4eb1c9a183c29f481fa98a045a40ec86d10f61c0c43f48158c02183c12c47f78f1a04f23f9c1470d96390a391cd5b01561c8a3e8c32724b51e9e22b89c284af0ed412b4791831606141c082c08e3b4e0429f45d1862e0c444844457932e1c740c38457027a0cb425281850ab2004c0c5936b0f22174433c825d0d860d0c2dd82c1235204a426345d190e2174437f89968ba3250418785d08f23061c0c4818b030a0e041608225043a04cc306867e8f0f0894307821c8e93024c465445788ae265c38ec709132119aea438e3e88af115c38e8351068614b409e86cd0abe15642a8800b0026062c0c28019231a11243a4832d1ada0b041fa8133087a19aa3a4c13d003a158c0c2853d1ada50d238ec4571bee0074009852d077604f4366855f0ac6061400c919b26d611246b684810e3a14f4304950c8e3b154409e85590ac6062c29f84e3131e548c140861d0b7619ae0098559231a20ec4b6898708d6445a32ec47711dd187e2f388a28a4317f43094457933a21c42c9865d0dfe061409e8d6d060e0da40c3818b136e275c4d58521072e140c23b81771166187c335845706860e0417d88db021205943aa87392232214a22bc3970d9204f41b4813f0316061416080e902a61d1c8a488150f16059c22b86ea8cd70c3c49e465d8b2621c409e832d031606140bb8e290cba1bfc4dd88b90a461c74335810902ca56243aa80e90e720b0442c83811c7e237a38ec185027a0cb432e86ff137605dc45c85231c52062c4a0810b0ba256241c0943a8cd7061409e832d0dfe061c0c58e2d24360d0c48282c101d21f9c3a391492842216232ec1771c5204f41b489b713ae22cc290865d021219ac085893c8cd706146b689ab0a060cb40c3818b1c5a486c1a188ff058203a40a9874712ea214a32ec16522921e541df827510a5187e290818703160614333866f127a0c0417e810906860594160875501d24faa2e8c9d71282237c42c83910e9238fa2c9c59313ae1c244e945938e061bfc4e6456184ca0efa1bec14706f911c60859408878b0e541c8889284af17dc12b43a98dfa25821cec70b0e0a275a1bec6cd076e45a216ccdc9137e1c244e141f988da215a0dec1870312549413982570bee37c20a7c70312f900962888804801b003401283a707523744aaa400d804a00340de83430316061419582c3058204a40a7818704021acc08b41bd829e003401283a7074a0eac1a185590ac6062c0c28693037a)) (q (ReplayFast.packedGroup 6 0x20d44b1445d8cf214c422e89c5079e0f449cb885d262a240444585e7116a14640598465233e059a4a0c51d251e356a48fc5f310b921ce1db91e48f7721cc488883d02de22840bc894708da1eea488c45d1319240e1978e1691ff09cc00c4433879e0f44219845a91fb1c2c38289d891f3215437e885a900b143440248b7871614444cd8025008235641fa857b122122ae1e983cf116d22a61cf88aa88bb117445448f582ea22ea3c4c3d3079e1e22256c4ad02c923ae29592388f6b148c3da44ada3a612b2471c63f06e9117641e845d12de05dc450846b0f75236620284070a9200141f848c787e2234a459c405266a22ca461c5070a7e139432594491e5a4c8c24f47bb872a1eea45fc5a505951eee05687ba91170e4c1ca888a9173199c25548b790964c0a459c5f3005d22c62a5844888170fbc1f68005081522ae05987ba913f0fa49da489d8a1214fa440c63911dd117622e8177114120a6147831f1bdd1e2642587c90959133e3df848888bb11cc267845d0f1216fc44f4789899e1e242df8467105202b441e4829872a1eee1e783d10a4e46840b34789933e117629483cf07a21e24233883d015a11723c4c52907461b240a0883d0f123ac43aa884b02f6140c4394789899e14244c2817d128e1c0c4c9864b101624e222ec45d0f761d7403044cf933222a40bd852711021b1c0a083d307a222743c48755191a133c6fb8828913b141443948819332149c0bd88a9072a1bfc363814107a60f4442d889d110122a60be8946913f05f44b3489d8a0a4a3c758468d8d1a131a43ec3d3079e1ed608584ad0f9e1d7472a44cf88e60f440a084cf0a4e0f4c363878909f202cc1e7853f0a5a477c3ac872108ca17b44cf44cf8eaa477a230c5190f2a1e743da879308c2133c29c424f849e21f4385870d0e0a34aa43ec24f10fa33343808cd08adb15b473a48998e123632444c02314a1220e0118a7690fb1bf43838cce90db294c3838a5490d3294453b88658e1229d242fd4f71a0521660f4885384f64e3a426c399034a09ac11c484b87a20f4c3c448498b66111241dd38918ea343c31d8d24906f363c62f483183de0232413c8271e5207048354827837e072c77f4825a0a2075c8504821869a45aa005c00b123d207600588f4900b002c42f47f3801621923e9c00b10d11e9e00588fc8f23002c6d84749801634f238cc00b1a5d1b8e0058d5e8c4f002c69c45db8016176a30fc00b1a9100a600580288bf7002ca2645d18016189a2c9c00b12fd159600588b28ac7002c4bd455f801625c22acc00b113d1546005888888af002c2fd42b380160aca1e3c00b12910f1600588b8873b002c4a1437d8016240a1bac00b11c50b6600588d884af002c45b421b801622c20e9c00b115106f6005889c8313002c3e941878016220a0c2c00b0dc505ce005887c827b002c2b2402180160082076d24d0dc102761a286db0c5900760c78dca8017007400540718bda22f2005c00b00e100366a581c703a63f42005c00b01da0032038c18700e20df40058189030a20dc2e8826b11d6095c04e813d02f60e0484b4071830e06f4134807102e623e20dec187037a01c6005825700e106f6475826b106d061e0058187030a417484a81c1037e3c7409c90c681db05e4076418b8a5646320b9c70b11fd05c68448171217e07047a4417183b6070c78840b9870a198204ec61f0b26258200cc3650fe5004e0c7821a801702740098019001609f400e80710dfe115c0a68e3c813b004c00c800b04f609f441b88c712ca02744ab83751c7e1d1c8a481df03790276005827d100a004e009800a8033002c04e80138312061c2fb83b504be004c00c8d83016d0276005801d04fa25841ce817100e1002e005801d04fe027436680b9076205cc0c584571289062e16c917702fd02e604e801d03160f1c05c83c51076214a05cc187030a0edc29a80a5017205b43039489025e19fa1e2c18b078a0f1c005827f04c21544385836b115649cc8af4551803a265a1e3c01d06fa062e005827f128905ce0a2838722d10276005827f003a02744298e2b106d0276038839d013a05cc4b088eb0c3e04f40bd817710da22646d3832d0eaa355c3c841738dfe05c60bd87a6813b01c41be896480e30e74961400b8abe15642a881870ac605cc14083c907860f1c005814502e245a4a6087491b32230c0df8da08017002c00c809d05020f1c1e183c902e6061c0c58185104245a40a387190266475440e807090430a040058019013a0f240b98187103a35bc45f81bf1aed187e2c9895d0df625921d9c5071acd0df60bd845686eb05ec4364173803a214c41288270d8e0dd41be88370e161c2437f8849109a21640b98d37104220c40a080b3273e477a1bec827104a079c00e885304c20f0c1e383b310b2212c1be84eb1042187c8cd43b38dfa0eca0b9c17308ad20ee3858848876705f442443a98766210200ec01d10750b666e682d912ad0e761ce83a912c924f69d38bd692771c1453f4937a4c25352498d34b27161bc2497c61b0b821872493c05b006a16044ad42ef85ea0bbc1b04295852a4e12491c675052e0bfa405c53f026a202a48fc50d0c9651242ee85d70dc21aec1a285b1240a159248dc5b72805245e13d916692230e2caab490d8ae615c436e490981be0b5408749058ca624e433248fda44e) (q (ReplayFast.packedGroup 6 0x10ec2d28ec889130f7424447bb872230123c4c7bb0f110cd66c18788847f0e4c3ed87e50eda1c9419a823e8f9f0a1499e47cb8cbe43823e4cead13411f0e2418be28ea31bf43a847bf84fe18c23ddc3b50bee09ec8b981e90e0e35e466185a70cf64f3a3dbc27329f11e2637e870b19891d765468b3109062c723a8c7071a411c5638086fd1a3d1bb613582711729195658e826716611706288886689b319dc017422b8eaa1d5c38a87830455133e0c78892895b0eac433827f123a136c00a86f52336167c19187fe88cb09fca40445d875617dc13e8d79244e520433b845b868e4f3a146c1e9076a17dc13d8d7922e60a3431485a706fa245a126c5f70e560ed413d9173258a35e4366837b049a4ad2219c27f28e10f4e197811087a3169449243cf88fa04f21e6c53106860d248cd93bd0fa50cde29884790a1a1b2c36e91810caa0d0c1a487d32776466a12bc6bf0d86186431f85b103a506ee26c89110e02267c0dd817508b906ee450845d07560f3421981bb0bde1f4a0ddc989122214741e685e710fa06ec33386a504ae17dc23288e884af0f343a8845d07561bd426d93830b82516427589110a3a0dfc36584330f7613fc09f82570f12042419b80ed111a0c8c180433788ba0d541e842578ea211749c183cd08660f3c19e82570c4a0cdc08483d186460bfa19bc9110a3a0f4c1e784ac84af170409e87190b2e3a220ddc9110a3a21f422e83ab079a1d441bf86cb086606ec3dd84ff027e0f4c1e7845b1156536419e83370f921f3c39c875d02aa059c06288331d6a1bb41e386850c4e201412b85c909c645f4ac743cd8376264c22e83d110720f343a8837f23ae136c0b985a50b32199c28a843307561f4c3dd891109fe04fc1e789891156116c74484670d62186c1e48e4a87a3244426c8701133d0f362a9855b0ea2117448881d31b76563c9c1862f0a1a267c28d81bb0f76244427f813f079a0f4c1e8899f0d921c043c584cf135111964888519079e0f4423244d98376264a219c1bb0f76244427f813f07a60f443db84d90a3210cc4e786c7247510ce48885190f7613fc1e983cf0e021c1c4ec8433116a22a429c89010fb635e49cb87c70cce14c4a6c89b888672444383870113b214643dd84ff014a179c21947b7922211b426c87b70e0e21523dbc1bb109d1d460dd891113321c1c4c944d98a96152422e87bb07a60dfc26c85930c5e06f44c288ef122513662ee958e891714340c386dc88bb06ec48889470e1a264a0ddc1bb08ba122c26c89d90d8e1eec48884ff027e0f4c1e8832f10b61d444708e3f0f6e1d1a3a8c7bb122213fc09f83d307a205d446d88bb1282241a26cc48b122206ec22e87bb07a60f4437e93b709b21d543a8832f11f24e9c46e817511b622d46ad89008f6f1edc3c5448b8376122c3a8899f09b31eec48884ff027e0f4c1e886c90a361362245c45d293226140dd848b133d1ede28e88f489171eec48884ff07a20f4c28d813f0d921e2c3df83cd091218bc48e88cd223220f222ec45d128d116e3dd891109fe0f4c1e787cb29b106ee48885190f860b3422e81bb0f6e116c363845d094e20d44a1881d11fa253222dc45d0f860b340dd87b70d8e116c43e889b116a52644b688a50916224222dc7bb12a2116c4dc8755293225b439c89188f6f1eec48884ff027e0f4c1e884d90eba1edc41a825d11360ed447647b78f7604fc48884ff07a20f4c26c875d08b63954450445b914e3f9c42241bb8f76244427f813f079e0f443609315014a360c15986770bce06ec2db89251252212c3db892d08b611b4422492d8f7604fc48884ff262a199c4554929879a0f3c7328e890b0638340e18dec924b463420680631ab91f0e3e1890b864e19ec91383b11af217cc2f78925121604f248cc9a328022462492c5b70d85242e491941b28fd1f0e22e87c30d8e24b43dd891109fe0f441e9813f106a24d428b878b0fb614e423688328f871f0c496893f293225b4499848b12151f0e1e783d10cf638cc8bb9227245214542f387c3112a35e44808465a3be02cc23248958cf638cc272888b2452489c2f985ef03a6515409e488b852e36da3e1c89b116a4e0c301949c88bb2444382845d133e0e441c983950f8622546c188e88f8745dc33d8d791115117648887050e161f0c4b3845d124a25a4245892892d33f3c6cd864d065a074c33e86be924b1f0c22e89110e161c144b388fd92da122c489445d92221c2c22e88fc8f87244438587bb09fe25a43e188fd135a26e42458517124a0cb44b7893f10fa22d405282b30bce19442198469127225e24b7c7bb122213fc91391750bce25e423484328f8725a44888705133e1f0c489896d8d962f6c6cd83850c9a137426d85dd0bae34ec1ce834d0c5a1bc42f981d28f872614245c9110f765004078874b0f86122a4b4c9110e0a267c40e89110e161eec1b489b90f4e24fc1878905124a0a144b486671b7e22d46c1890104d250724b4c9110a2e4c5443e88b4920b0cb4482496792ce09741a1845d1b6626124b3c9b313b2512400585dd0bae259633e86730279258e2e1918092c30a14186823292bf17bc6dd4465a33e11920f5c1ed03d64c9a1f4c3e9004125762bc866091db477c476495b8a1e453a245c3cd07a613ec2454957843619f41584949a6be376c2eb8187128b17cc6d749439372) (ReplayFast.packedGroup 6 0x19fa070c16f0cf214c43668387028a24ec262820b0e2a11f423f809902ba03e40108897011a05ac05d86f906c2094c25280e08117171c04548dd91ba2dd24a6c0ad166d251e4a18c59199a18ec65e4943a44a316c31a8c54928317bc2e5493fa4be465c2524715870e03ec14887149277137496c493594f618ec51c49338b9604f2496d3b505d2256a494c9f7140224963848a02923313f427d8a7085d7379c96584408543441c17582a12201244e1cb8911874254a2483c46f19b9240623e84c491fb4b2c96d849a91f311bc65548f5a32e4c448b9403380660092316c47d0c5922ee08f88ba8e2b057404cc0990e2923b62f0891691d311242ad85530d25239e0f4827b043923865b086fd16bd237631d8635168522ee08a8020915322a453e870714fd22a637e870114f51e963d28b870e0e2e223d2c6fd0e022e123c4c7890e1624ea3c4ca570dfa295200bc335055e0dfc2f0891d095a005c48b91a7271a1e92256c27f04030e94a5b4017895a237419a82af10ce143442a88a911c2298c19a88bb095a215446e8cff0d2a0abc48e827f0bc20dfc19493e507960d3c111809f2a4206cc00b81270f12080464847898e021e22256c335095a0aba470cc9118ce33ec4b08cee91bb0cd448e82af04fe17841bf854129020d3c9c748bb82ea0aba454caff0e022c0242ac179055d21163338d788f870f1c6bc47bb8c023fc23aec39d0be620e237bcfab21b2030c80542af866a0abc9a78a630dee32c41398bd08def1eec37b8a63066a0abc9a7875d111a32c442a8cff17a20d9c5b58aeb0a523ac40568755229218f439c879508d636f41df8cd519de1c0c1838cfb0c9624e23dbcfad0dd23eba37bca63066a0abc9a7875d111a028c6fb87b70f76025405d8f510b7e4d3c2848de90c1e1bdc8c04543815a18f2119c3171b7a08cc39c83390a851eee0bb82ae8ebb05ec1574547871236ca075c0eb0a8d0abe1578cf88bb70e242f0885912390abe15785db02fd19c62fb8dbb272e136c6bc86770ce2213c0e994548bb732c438285db1b0633fa2edca63115232c4382870d055e1d742ed8cfe8ebb2bfc3e18c368bb7298c19a82af19621c34382884511521edc44686ed12da225415985db0f7616dc3ae954b15d51d7639c87970eba0efa454ccb10e0a1c341578335115205fa45ac8e704b122ae2f1839c91532474422ccff262a029431085f30bde04f43248cfa855f0cd4531935f0bba175c658870d0e0a22a41578cff1af20e7467d42af88da144448a87b7012a211467d8b6b19fe1af410d8ddb0c5e4d7c2eb85dd073a22542f986f10a2a059c31e8755011e1dec0128c67192203a415748a9866a0bcc67f484f873a560a38ac09b0041176e1b483651581000e06f800288af178c2ed93e708ae19dcac14003821e1d0c00146ed89fe2baa19aca63109e0cd4376827117c91bb6376817d066a1bb4531884f11520dec38a8d1a849b360c12648a984d630e2452c5a70d351ede3db88ec866b0cd40be86ed909e298c13a8cb0866b213c53188a5066a09c45f0433594c6213c45283350e0e09c45f1433594c6213c19a88a50dda098437e88a904e22f9a454c8d5068e0cbc2fb8d79116a2182452c335109e298c1bd88a904d6229461a48a9866a0dec45486fd0e0e0cd41bd884f04c2298c3c4832f022209ac61d478984d630da19ac33502fe213c5318789115609cc3858be0915709c45dd47899156051419a81e9070e1e2446e86ff1a3a1b341da88ba91bb1c2c3c4c7891157213c53188e1109e23745314335909e298c47488f51b060cd445548f5866a3302476cb9504da2eea474c8dd11c309b43858c3491bb09ac609471591aa05d412687151a4523361b7815491770a341b0484f8cf633f236cc2b30b6e0cb49fc467b8cf605f436c4751813e480a36cc67b0ea237dc36c8cb08ebb0c1c36247518cf632c436c884f02ee34dc611884506d62dac648941523bd19ee33d83bb0ea119ee531867b0ea21d7445d8b791156008c639839506d61c2468c85f7244e3ac4a468c9c91771d743a8867b1b0622aa3aec70b196119ee3a8875d186a0dac531802318e619ec5bc839323be45243ca8da48cf71d745318751186a19ec455c6ff1a3919ee0118c7307260dac38493151a32199c33d80af193a0c249a447bb87261eea3aec70b0ea3298c3ae8cb104fa1d440118c7311562f840bc8afd1c7e024c3a3874d22921cdc45d8d190c6e1bec0828d1d0b9a360c2fb8b790c3202b46c548bb94c605d45bc80ad00c2117468e48ab8ea20dec452c8d51a3205d412688a48ea3298c455817908da298c45d87070ea22bfc5f18d832a9a02b45bd48bb94c605d437e845d16022df45f38093015a20ca45ad2271b5219dc9a948ab86f622a646a8175049a1d42453c27906523faa3c4c7891981229637d8d1c91431ce49d34095815a025244dc28b112348fc9d3475d99621d7467c870719f51d76531832f02ea05e44488cf9111a1d74056846d0e4620cc558489186f609fc0888cf90dfa33fa446cbd101262baa43ec3070d85216e073802090ab0e5c1ca8b7c83770f1c98a40eb837603aa001c1bb0005151e0dd85468e2306ec388484f8e1233ea425c47322d921161ca839316611b6637f8cfe88670dec21945018a0218ec36c483d88e61dda419d1431b21201613380708fff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167405681431fc23fc403d81c502723ff2108d45f0981050e3808707138a311a03dc07b00de050c10843c1988a1bf462141438dfa310c0a18ca4842331140a18ca683bb206426341c9815e02b459a406b80d603840ba80ba832f1c1c684406b81ae03841bd8a35040201ac2cb85ff032e1324a4785fd0c0a152c0f68223043e00ec4dd8179124207749488a9e832f01ac070837b146a0eac1e5813906521a343028c5d286611b4387406b81c20dec51a820101ae01ac09c83cb025a0eac2648b77098d01ae070837b146a08049a58f0901c228d41bd820101ae4f8c03584c90782523c194837b040205e409784c70b4217f41be81ed240e51ec111406b81c20ca429b8a3506f608049a593e30a620eac37a85f30bde04d409786830dc60df430e8475032e130c035844108fe26dc1f58896832f14dc070837b146a080429883ab0dea1a0c2f9837d0c3a11d42f786e302f21b349a593e3096a0ffc0cb9479296a0d841088d4f103e1a840638ef903923c020cbc9b90442065c07349218b4624844cb91929777208c1bd8ea107952de61d587d296ef23142d089cc899345bc2cf84c896eb3c640608f88808b04a4096804511752dae8c086df0a1a4eaa5b0c1af10c52c0631c8b768d1b1c9c75e81210d190d7e366835e958315c4a1643fd87fa166426340e786aa039c44b49cf8a9a45c24ddc3292865258e7fe90c5018e3c9a431c68f0601206623e86928faf1694a2f435188fa0d422b6c3ff00d5144e8cb932b06010d4e26e84db12764cac261429581320564091c12305290d46343886280cb14c43eb918900c9035e070837b294e03841bd8a3501ae2b041e5834f0a8251b2129c56d103d035e29b80d704a616ec23a425381c228d41bd8ac128e2035c75e83cb069e0d34129855f0d664b741119433058a04cc0ee425381ae16ec4e780e1146a0dec56094711d7a077623681dc81af03841bd8a3515820f2c1c7835306a20d3c1a689bb02ea20d4361855f0cfa4b7430a8223011e4bf458080d702ae094a06bc6c30abe18542f3861d08ce199c29b851325fe12ec220806d12c6146c37588190e6e035c06e80ad04d6271a4b1caff01ae1ccc39a91490e72258c6c88d0a960314dc51a8ac10d86157c23a861c95ff02b40578b3884a7094c30a8223043e17f401d854b033d270ea1f822284a717642af85630d750776129953703ba270a57ec9bf0d892b6679c8fab019a4362560c32f01c125ee4bd90e0946b09fc07049bf887627642214827a0fe209c79381c1213d209e0eb959a904b26fc413882493b300dcab849d7a0fe275c0ec81bf216d275e87981c3213d274e0ba80e093a34b9c26045d584f207a41bd93450ba9273e09692ad098d04c61fe86c3026211024e6c61b125e17f24e4c6b70c39271e59c86fd166d271628e89bd1ab516368b0858c9387071478549bf904e3c324ddc17901c126e6111857d043926de277862b06c126ce01080990119266e27e8c2883532594a5a920681c314dc07081a90e52478c43685e1123a508c19b862f133626cc52989e5147e293c4b08a3093671c345378a4713d236b451c486d90da1c343858a7a935328ec5158a71140627ac6989400835303840d485e3123a18fc4d489b1949a1f563828a6a835329a43858a4c81c303843ea81a9136108d611a884c835324740d48647026e21664af86e3027a17cc6a947d5936224742f0838910b203844d8891d122a143497c84dd0bc24d7c1c48537026e05fc98a88730dc6160490980630fa926c607089ad8a8e32d43838cb6922330643838c168a8f1c343858d0681c314dc070942302fe03842a3846d135a146c48a84df09b613742a085db0bc6178408d922d2782130c333896512220fdc0f685cb0bce1bac40c872108c602bc60749ad81c2178c48e863f1352151c65c49ab89fe1352070c0e10a8e0f5a4d0c8710b7624fa1ebccb70dfa32e2070c6c10a8e14dc236817f0a624e5c36080bb116a03841eb45478a6e2684a11817f1342178c48e863f1352245426e862f0a82151ca118705278231bc5798cf71b5a32624d4c91f12be04f24d3c315134526864d089a58e161c1468549a3872a268a4d0c70b1341260e2b18982934321742f7825d071e19e4360891f23c614c49cb89a11f9e04f42db86510d75268e13689a29343325c6148b7118da323413689a0934746546ad49a186ca523245ac0ad015e2ca23f5c43b006e110a15cc531272d064e13d81e907020ae410f87eb0c2a027c0c988b4933f186c30c85b106f926761348a2c933724744af8945037926662d2859908851ea61f6857f0f51265e04f822293271b8c6a9499188f213040339238930719e435d85bb130526361cb839116a9258e54a8d5b15710f164b183c4931714c4719498996b22ceca008a88930711e429886791c36260c6a9498789fe13ec56c4985898a260e260811f24f525fe63e8d1528022c2a4bed2f5044125ee80d848721a125e68d48977a9a204ea299c11b0a6648b445f84c2875307a41d446638cc61aea49aca35126925d601b9144926b24d453749718c4613024b7c3eb0881259e1848e2292b7318c57380f119c125468ef8a1c8fef110c21e857507e91c560f682228df31b340f487f68b8f0e1c010809901f20572070c679041a16ec070812f0d85094e793909f038e43120b5d1b30aea) (ReplayFast.packedGroup 6 0xf1c6e14daf88b23e22323c64703a5233e0ce83150ece233a6d0cda10809210e14288429b4b074c8c044d98be613626b0d401062a48825ddc1e9074e09fc1bd88670bc224742718bbb271d1b966b08754899313249bc465987121b9432c938e9b474f949c74da19a6636662d08d95a32e09626c9c145070e1be26c7c679005d363665784711969362e635870d18a535ee640870d192935de5ab870d16dd35d61cd93f09adf257c4c186858a9235ba223c685078e074c2234d6f8be61e423bac27d0bee1dd26b6ca6719e62f546de8aee9ad715041904d679482024c5d74d6597ae44645344d638dfa2dc26abcaf30dfa2bc2319cb6f0e022dca2b0c95f122a24742f188ab09b6355a1b3d14b06ce0e4c2b045a3a44e18cc2d1810c99f30dec80249c198161c1c604428384c60a0a3f0c37f272e136c6af477590c21f844e04321870a19346cd8321051e1dd262dccf90dfa316a59dcb3b151219745ac45258eb6206c2924d618e7220346534c7b98c61c0463d4d5f92be1f0c2ee91809aaf18fc37885f30279352e2fb922725690a3614686f89a934d7c28894590af21d7410d4d47923a257c98a80a50b3e06f26a2c91d10ce257c0de84db0be6475a6a1ca2b0d7a28a26a0c355068e0b1269ecde7044134eea24800b0bba175c16c42fd8d860bfc17e85b1283534e631f86ba9a630e5c1ca8b729a5f0d9c1b48a9a96f32de45bb4d238a1a4f0c19b4d218bce17c46904bc39a462f0c3858bf29a471c1437e8bc09a431bac2b194969a3f11f46db4d1d84e20672502ca050e0a27da68cca050dfa280a13ccd1904f22f0a68cc7050e022efa5f7d1a30dfa1c045f74d15941a1c1450c4a3d947a1bf451d4cfd94961bf45244cfb875a47e251ac5f514692e261cb8b8691c32384382870b17112c2e570870d16152c860c78b2099f32c343808b0899c327b437e89ea99ab1ee461a4cd1966e1c1c59a4ccf98561c0461343c187821c1c3808c46998b2bcc3808aee99872f643808bd499832bc43838aee997b4f6c5eb4cb194c225844f34ca9942a1c1c50b4ca786ee56246c880e9011e0b14a3b8222993b2c8c3838b2096a32d443838b52990b2a8c3838aa098fb2b443838ad298e732a43838ca6974f2e9c3838ba8976b2ed43838bb298c731f43838c7e98b72c2c3838b0c98b30e8436494ca98ab547ca4c952c9877177c8da45a38b46506a61cc37f0c9a366c2a0863106560d343ba4a358b66186a44fc50d113d26ce57f8a34857b09fc15e4907920e29aa44bc897136503ce01680f2891b145c246420789da081a006c00d1a891d762a9875c931b0e544c648ed871223b22edc5410bb5005e0328016911719d44454c378d663592595c57f1655123627d848c840f137c103482390463a82269c37309a530d627f85388acb0e2c2b24bf1aa9e2afa5f2c393072a2cd25f0c065141d2f6e4af8385130606f426e86df0bba074c37193fe97a30dac1b48af096f31c142368a6a9243248442e4b7788da29324c1c385037a1b82490c91f0bde260a453cc870e0e3212350c4ff155906a634081a88caf2b7c3838adc8ca31c0460d45d589062efa223c3850cae1b7a13cc70d17e107ceab18c1a83430a0462e40e19f9e194409e403f888e07ca01dc1a1007e00ec0124033806200ca032c0e106f6019413c8175114e05e410083a704f207a43508e0b000a027c2ea42998532382a035c04727b2483a032c0e102ea02ec5bb892102f221bc23c827f00d60dec29b8201103222a44d485310756475c08885f3057a0194264812f267e2de42dc80b31a9d2de68d485df08ea027c560861c96ef0384490817510de09fc035837b106a0cbc2199481069a055c05d870f16ee2de437e8a2b147611345244b79945a28f4525844d8616113252fca5f0dfa29725bbca350dfa28ac0598a02946b28b40598a049377291c3838a48935328a43838a2a9243038413f806b06f6248410089a9065226ec2f08541028628d454fc70114cd28d65168a7d14960c4c71349bb80d6248445480e106f609fc100817500d602ec3878a350dfa28ac50189bb149128d6070837b04fe08043878175017624840358a2d140a292c4ddc1a501663f8a4d4c92101c20dec13f82011352219c48e89d3288a26ec1e5812f1275274e1bd827f290226ee1a7946c935303841bd827f040205d4490806b02f226ec37e89a8937728f44dd830b149526ee53f8a4b14e628f471189ec8947128c51649b79bc644ca490c0e104fe14c48eb84c9057a1a34490891d0b0242424cbc0b314512486070827f06f604440ba832902f20c1c8f1883500d626a43838a6f148e27a47118a38903328043838a028e1f1f4475e44a3a3be281215ac09902b24e1206bd1b31b8e087a035c0e100d609e406b93e313a61c3c15c88db074e09e40f4837b23b2128c2fa91c30402498426380bd24aa0ad2387c1790d43456c3a888a70ba913262f78b78885b2ae43808ab487d717bc09e42bd86f604e408842119fe6032478e4143836a4d2c2ce861480f74cbc0e58fe080d728d4070806b26f2035c1bd8175040205e405d807b1d7a050c43385e1123a0af426e84db0c3216cc216821082871e9405683eb1a12050c37e86e9194a310c0d28fe887d71c043838d0a8287342437e8591188501ee23680bb0a6e11d430d86190bbe17842de951f0f4a)) (q (ReplayFast.packedGroup 6 0x211c5c98a231806024c1cd8d72908f050433d851709fa11dc4238a2514361d543ab839b021635f438f89af0896272a423cb9f108e2e325cfc4fd173d2ea64f08aa9173f11b45cac39b155f042c4d747b98a2e2c3c54189f11c7e1ee466a46538f9219440448653155d2b7e515949914452abe4b68b36914f2adca4c8aae8ca70de4196896d0ca628aa3e4c65101121f2427e870b0dfa2ca460d886d18262b7c594851d143a08fc4534adf8212042c0868bfe90db0cb448f8d8510ba17bc07047c98ca2241404485370f9205fa33ac67514391f2604486510f921a7435e8d43183221b42368ade971719e470b4adf8a3a14e48a987da8f932ca459b870512da2ce2328c6510f92022456f8b3506521b4c5c58cf907812e2e514832906f21b4c5cc8179156a024c1e0811104c202b4236883295bf1c1c3e4c0890ca22cb43e4832906f228ac1e08653822233e40bc8261173602b42368652958b1c0461947c982f20ca466787bd06f2111c3458d45022209843e48ab51452211c5cc47c98f922b1456f8b8d108e286a56fc47118412b165318aa7972a211e23688468f932b1455846518112194456f87c9184e1ef438687011826304460d8471088e2ffa328c7c90d1619445538c168ca31a2c3868650961713fc27d8aae95bf2ca43868b34958b2abc2388aa892230c7c090868f060216a426348af956a1c1c55b48a782c61d4e3a981f890db13f427d8c308f93244438687c88f7311b44f8423f916a2872044c089047e05d46074793956a4e9c5cc47898f724e9a375c55527f90226044823f02ea314a36cc0931745195e5628707158d175663186fd18f50e8608b92b31e1108d656486fd158d02fe5d486fd175502260ba823f07421bac15780890db205bc05f8d47196a195c43684ff114e02bc0fc866d046a1f6a044c175011102fe147831f023202fc6cf94191ab9022611f83a10db205bc29b85d501122932375c6c102de05d4032868b0bab195c2ea87070dd629522eac5d514a51bae56f848317811afe3c981f888ab11544e543a1874205d409b45ed8cda292a11ac77f0eda09ac1898235115d0e860ba823f197208fc58583a10a361bf45c582af173e1afc2a08c870f1219bc2f6846d0dd6472461a4b9f949a120c5db4b8b80ca25a45e184830f112c2e0ba816f15ad2c16334866f148d2bde237853895770c446244aa78e0a31123e4c70b188509e667f866d193108fe13c823f0f921c345fc47c984f208fc1dd85370e0a1c343858c451452310c6a382f3011109e611f82790e1a31aa13cc23f04f2151e3868a6684f3151c11f83bb04f2351c09b42798a8e08fc1dd853702de1c1413c8089a62a02941db80a3070a051c4af868b0be61f240de80890dbe48bc703860118b909e613c8483161512263178488947713fc27d8af68a8f08fc2a343338f2614e211fc23f066615042b08a2d8e0a31ba33ac705145908fe11f8333146625b43ea423f866608fc33a8b8b14762a9c179870517f928ee27f8953a74e1dc639c87dd03f119d64b68705185508fe19983bb0cea1c143b88a3b055e254c1799177103a029498a8abb0bce199ca96823e94771b044a9c16f15911dc619986750e0a0eec4a982af09fe1dc48bb80a5262a179c3338483047e2e7a4a9c6c10ee3120c5d54675865a05bc32687051b361dc433a8af28ee3366c2e687050c9a0cb413684d317b219d658280a489a7079c2694333866619d43858bfa8d7f0e041968147075e0a3c4a98e83240e0b6233ac32d0e0a1c2c7138c468ca7553455b43338ca60ccc51d44af8cea50c2199c26d095e02948bb85e7262a199c3858c4f015e0c3c0d2887f047a0ccc5ed8770895f1c143858c7e847f02bc236826d03f21f6c11f876d095e0b4411e46538e161c1436c8d0a82af0cb432981572b0e1afc36282930b621a6a51dc70b1475389e9e982b29b5317dc6d44e25850a0e64a4890869c47360c1274e21a6da4c7c30a4e1d839e3f4270dc10b23ea494a70cc285034a395408591f4840b0dc4363880d0409383e193813a9c07380c782908b039e415a706c345253938260048005024d381e30180a49c07380c0e181db1e25380e86081c11e9537feabc8f389bfb01041f84dfba7aa55c258fcb1f031e2d02407c80f20fd37e62cf813c9beb143448a46598a1a196234cc221044616041a786989be3042c33793f09bdf35e42fb87790b4e09626f6cd992351374e1a28dd2988331043c84de592be4c54052859f09151f162eb85dd03a6259468f43c792be1a141e342c38a060a3c95782c301d218bc3e242e182160b8472a4d6fa6d2488a691c3bb29860c6c63a403b871614449b0803a8ef3257c6bc939709b605ca396c2850d921cb43bc86e917b71e0c99e494592be348c42c87d30dc61914a8d43c792be122c0c385dd078e074a1b3c36723bd1a2e4a28bda888f257c6b792290d16111a6b0c3691ac137861b794529ba3131c49d8719230103fe333810927e103de07b80ff00410b5e8a482d6915709a418d83be88af0ed422b84db27221bd42fc88aa9a4711e4691433f867e31e21e3c3c720f9220623b88808c3f0e1430f4dcf8b620df44e14dcd8bee35e433b93ce9b9348fc1454dc784ea504a6e2c507093d14962928e5490ff21fc6e1c7951b7536f62db85df0c3936ee1c98269282536de31d88ee9b63) (q (ReplayFast.packedGroup 6 0x16d433394ef212a04bc930811c965329243858a3e8f0b2d243858b528667145c62087cf29f60ccc3c2421582de0cd428b8215133614e43ed9149144a2c746468d96963b2cdc3858b28842b37c414d812f026a04e410a81b524c24c2c9c585b11639085605d8387060e145c14d85371c3611d430486112a0e0854965815d0882136c27c850f07ee1bc429c86670fb61dfc3e384ab08ee1f3c6474e1ba16a402c79c8237039e44ac30391269be30a045c785371be204e486c8f1d08ea16ec0e790da9c33449c83f81db1e7137c65c79095036a36240a14b25a17242ac2108f0c96472c9437e8b22804322ec9c3802099df2d245448b5912c22d7263dccf719ba146423489aa85570aacabf4859a80233ba3e2c91f04ba0d341a18c7b0f8a52f442c474f850a079c3a7940095332a64a008bb89abb261c28b8d5d15110276272809c9b97098c6e54def952616d45694dcb831e079c3638399050a0c2c9b986d526f536de1a2957496432c84380818f1649368e5a287071685367e32b8c7d152222bc2dac0b30b692a465488707152535f654a86fd15252b5656a86fd15a52d1e5a386fd168931061cf8e18909f4d6c42781f11b9930460c78a8095932b2437e8d7c84573954085814106ca006418482850455228e23b8db6889f079c22788a29173304444083208f230ec44af919b18821e4426d85dd0db91bcea9685170a7226bc3ed810b2292477c60043d187a24c52227c5e7089e22e43794d978a2e35766ae85389b0b39540b380b3181535f6551818f158d2af654c818f157935763ed8c1ba29239546404ac995922a92443c3072965219e1d5837f10ce178448e84db16d6221a489c31518d91f4e4898c1b073232222fcd2170bf21f4a6aac28f1b2d351e1c485e116d61de24c2c679130a21725f8d51f17e254b22dac1a50b6919662f086588b6b0a141858d46826316d40984d478736386a57bc4fb15ed350e1d693929a3f0d546d148ab872622aa67fc3bb298533562368a6083e755840f943c589ce0f12405c50710151ee61cc87b898330e5460c4cbf86fe469a3e4c4a70f911a162a986848753051c1d44c7b8ce6347a3aec5490eb92fde1908bf689a70a6c269429986aa0a62115c399045524b6287892c84670da41194c73871251b21e2c4df078903b636780ec98c713fc54d4bf39646285c0ef8bf298930c649ae43df87be53ac0ff95a887bf420c1ef90dc988f42ac0e6910a988b0c640c782711b9504c633e8130988704d40124c3986da063c6184c3381fa237a618c30b0559308e1a1946498330e8c1cf8c1a85bf050408582de982702cc50e4a6f94e21c245374341850a0d0472a4ac9831e2b225f1c4ff1515213e2fb93d717c615c442748f3862a23ca498c931177250045d04931926232bc0788c52980721841a38dee97ff1c1467b40e3820e0524071485f8a6e217c53447cda45e317226bc91b05650b7e1cc82850a2e0c343368e2505be135c3e64bfd831e0a0a4f6c27113d92a5e0c78a9697f721ac2e54bf98626513a5fac6bd02fd2f9e6cd864d0d8a183461c4b7b97ce5452448c891284115460128b7b1bdd0e0e07d8383028a0a3c1d685511b0d2f9e0bc8cbe978f0e145e34be38bee18625edc379178f0ca48d34bc3a0da2c625e0cc8d14912eae13880d8975349840dc859d08852d569308b5503712e7ea9a85bc96fb06e412c46df8c1e1b7a5bdd15b242911be237878896eb49846aa4b558b4e131a3c4c78918692d3620c911c967311b4524444b889635f258ec92b1572076c585d135223a12a48214ab99e8e3bdc2548f3684233c9410895688aa346942a84a8da08212a488b493186e613fc0a948a79b2255dc50b482996ea030c0638eda83bb077426147bf8a9a152434d46ed96aa1bf45a9432b875618c49fb832b107217bc2f9860727d204f232ac44f1179134e00b87c90f7e0c84044833502f2298c05186ed111a20a4ab984d305161d548a487390fb62bac9d38be715ee1c045e38be30c9a562a269cb1d151a19545be84d30e0217346cd8b7a9053298c194837907560444223846d0176025413093c70e463d3c0d28b4c8f931f2428e87bf064202240328829114e05e4a8f889b0dfa29a4578828b247e359244dc89b15e5229e032851d02f21ef44b48cc511361c046b68dc914cd226e28e8a6b11362f62414c06506520de441a85311052475c088868b126202ec2f3860904c22ae44538707117a285255cc39f0a3a02ac2368d731302023c03dc06d00f52ac663987010dfa32924d2c46914b9229e50b82631179211e13392228f931efc190808900ca27ec58c817909062a2a3dfc2af0f7e21b44b489a510da25a41eb47bf935a1a2c09b47b983ce098c9b346e58b6e1aea329c4fd09fe2a4a328c0ad08da1506138954c86432fd4328832d01121f241bc865306421504219827f0f7e019400b8179069a0d3c1c7957302ae2c2c3dc86fd1672303455c8e5502161b923dccb37188e302c6f88c3086430c8437e8c2a8cf71bf455c4321965a19ec27f83211736311c5158e3b22310c8633d864d12d20c84ac58c2b0746288427f851d29c626bc61a87dd0e724e9c611810b171919ee0bc8ab70d7a25a41908ab9114e2ac455483a31be1194e3e4865107561efc3e48651075618c41308179106a022432984fd0cf61ee448285a31752) (ReplayFast.packedGroup 6 0x9fc67c82bd1b3e0c1c097823d1382042ca58866708da02b441c8d4f0c0a3f2211ec36f09fe147414587550e72055404792c0842b0644045851908da051c5488215256a1e2464e421596a20eac05d93c719a2120c700827f19390646485808b0eba0eac0c885f704fa116c1e9419181160cbc0c8808b19f202ec41a8335028e08545c8846d015a08f42a08aa8847b0a6c0858e550eaa1ce49d38a9706163f547e38e090331085628c828b0eaa0e7c0a08cf9042a22446f786c729220a1456542158b6a2eba0c8c1470ca6022c67c80bb07564f1c0c88a83161e2c9c59b911901261d343a587690efa30e436a8d1c8323194c28c80af032206ee0f380af08da07e43ed876d0f1221345434191889a2c4a09fc13f1b95051e0bc808b828e293414d8215028e0a8404582af014a4c542cf868303a60cdc179801705360acc4c381f881170bcc23080a5262a14dc2538191078e143492589150146022a0c8cd8305e611840c88c1711722aaa0c8c2f307a20bcc4c384a71b06118428b80a50bce4c544af8389123a17845bb87bb0a7206eca3087db0fbe160405392bd0eda1cdc9068261032208f469680da88c3158440e83d196ee261c28c853905671f7439c893115ad0a8615091e30566051c10a83c7055e1a141e889f714a6293c27d888113ca0e2c3bc8b77121d0f4615091e30566051c10a83c70a320abc342895f05360f442fb93971a8e1f0c3bc879109b617741b1838b08ce1b744c384610a7218bc3ed87dd22921ce43bd8a99274e2b7455e8c491d61118614d8b5d167618e45ac43d18542478c0a38215078e0abc5bb9545121e2d5a150c147054227dc51f839b050a0acc52987f9055e005c15c83d1141910fe4b08a4e87a328744fb814112a202ec05987551b565242150c2a1028e0f4415782b9181d0f46159814716ae32d43fc8d7a85430a8400b82af0452051c45a80bb056608545bb89452a8a271414d8cef162a1592150c147042a14dc5bb83d105422d5c0bf80fd004a023c42b8bb687a30acc0a3821512be0a6ca1183890bc224545b5848b09f2244c67742b3828e08543e2881d112a2ddc15782a1aa8a365c5ab41478e1a051c53382a1042a15846c188950566177421f85b7028e02942f393150cce0f442308a40887f360c5c743d188ce39e2150c2a1028e151a150c147042a1f143388561112a0abc52094dd003227ea0a3c70d0cee1e746c18c270f3a0854179814728c2029c4af81bb0cee1c341e38a3b23c60f4405285e7072609b434b8d83257a177405293150b3e0bcc29a895f05360e2448e846d241206242b985810d32484c0c88813054210fc66c41478f3a029498a859f042a0bcc6c186770e1a051c15780170d0621cc0e980a7066e28ec35f8ab5173211b413987d88d7f19dc10a879d05e61c340a382af014a4c542cf868303a60cdc51d8873002e029c2f3839304da1a5e23691b701b21ccc39a876d0e72211c4668aa0828f1e7405285e7262a167c333821505e6360c33b870d094e1a5c310891d08da1afc6048b9904e61182045c59f0a6a051c4af86cd0a1a37942e88e070c02022c3e647bb923a17843108b6b0d2d1e7633b870d0f3a0abc00b82b923c62f943dd8c091732510c59a47bb8f3a0abc15c80bb0cee085414d826d015e11b429b894502fe1596298895f1bb64d7c9d585650f76354a3cec70d0cee085429b879d0d0a0f1c43b887d09261de243ecb3517ca30bc75884fb0ea521de10a879d0a6e08a413680af017611b40bf868512be14441c5935f02e647043ddc6030f751e7633b879d1af619dc3868215053621dc43e8d790cce36fc6bb487d966a23fc5cc48779a8e309a422c8451b7d1e7633b8d7b04da19dc00c8d768cef085444a85610ce219dc98a80a505e6199c2f386bf08da2e3c600846190ee381423046bf84da11b40578461175e120c5654461861211841584677842a1f141578895103a158433886772a3a30042368391155e0c24a7682b10d7e1e7233bc2150ce202ec3e282af112a15841b2853708da306c0bf821b0cee16c45a5887d134531066b38aca983702bc136830900320ac43cd87371ae2036c0478bc300da310c9af932f0c1e3fb25e0c27b22e52d4e8a4879516930d9418a9376842b08544d6485d8cf21b0a10ac21500ca4e6c33c868d079e2e3c140829b16710f3e42e85ef123e14c42dd85b7079e261259cc6bb2652207a392ca1d016627da10ac90b042a0cd428b91bf1b064c54333951f0e4a2ddc29c87db0efe303c640830b0f9d1c96a8f870b0fca14e43928c968fcb11b45344725850a0c543ed87e50efe1c9499e82b104ea28aa58ec2750031244e5bb8d96921f145c29c87db229225444e28c0e8f0b0d9418a890e86671c2c5b84215866a08546c18d4b1af2199c1998b770e162ce46df8b7086670ccc640870b192d0cce142830b295e53a41428517295e53ec29c87db0fca4524392833289fb45243c28c1b0e162f02199ce5516ae0ac61b29002842b0cd40b7821505620ccc5a98b7686670a6c5bb8b490e16244a158c517163a13f40d2830b0666428433382b1036908560b78307042a2ddc5a48b538e1630a25a4cb770e160d9453489a316e108560b783350a2e08545a48b1d93362c7429c8d97072a1f6c38591491b092d265a484fd8f0a2ca44e284fd192d2d260d283070666)))) (q (q (ReplayFast.packedGroup 6 0x1ba457194d908ce16ecac583f7137d069e6ad87550e72069c42c44ad82f2028c104837f0536527c00f808b095a05d42668bc3164209ac7b544ad803e08241bf829b293e13340ba84ac899b022c26644ad879212b2266ccc51ab61d5439c808b09fe233444d8701236d12b6051808b17862c847b6831916dd0f06662889117aa1c0444d420982f2022c26683c102ea271c10480170866151c18588431855082604584cd095a08222a3cc0b0dfa3032256c08b099a12b400f899b12a513360ba808b003e13342a3827f002e10cc19781790aca1bb413581a50616423c0d9937f1d82027c8a845658aca1bf42da8c968acb16d40458c988a8f05e400f856504ce151c19a80a30116133419787d10e1e161c3768bc3034a0c2c7bd4587811605046ad875511361bf462c8c968acb022c591808b11361bf45eb4547aa3e022c1b681e70a8e35f45e180132231151e4488d56899b022c3d28d5b0eaa1ce42668bef274e05e462d44cd81160dec13f8017040216d455844ad973a1bf45cd4225844a1cec0fc4469a23250045ee4213a23250045ef42098cf62ada00fc01f02ea022c4d841478bda29f200fc4610d96022c14d8537095a1ca4502869d0cea13340a2821b27460e2c9af9423116e161c2aa85490aa616c4a9e85cd1a2a079c29a83b908d2007c15789571886556c10994be803f0db460c8e550216051c3aa89af0d923a9473787672a5e007c1044535864e135616c86c2899b46fc256c17913f6288425684612932133453187d109aa279c364839f02820dbc5f08a410e9e298226ac08b14d5133623084ad293213344f38a4129a62982266c4ad08c25264219949d04c2283c4f38a6106da079c0c7865d280218bc3a6958f0ed2461a256c08b09472a7c535446994961c1451f4465920e1bf442f4461811629ac37e8a68889b29c437e8a7287a311a452f43419a32128c37e806105e702cc51542e18a1e35fa150cd5b01560e7c6b740958736042c04a4253831e2842102c51709a9051e0a08340812b36d426689ae81230dbc14d818d25964294155408b812205d4045409181160244369837f028e081441a94990ce215846a4952d07a6098404a89fb178606ec12988cc8377146454081bb1505094ea968770812b146412982a1111a11b404a87230c7a0e6c60242a1aa5a0a8423682ad172a2aa2156d52d13890a8615082ad274e1d1c8a48e5518010ab65c994d317190a86145923f034d094e531825313c216d44f1425384a62b7ca698a1a84a716d4520420584a60a6c0458091028e0a1c102817917862f8c1568a8a84c7120c5894253811605e40488147040a094c131829b01160a1c15082e105722ab2170c88d159a2a741cd82df84e235ca150c25304c60a6c045828705421d1c8a482df05723f9c60042df9fce3242129c2630536022c14382df04a62ad45688d79110e32fa129c37f05361fe45548d790ef209f42cc85a7293e094a16fc29b01160a1c27f82df227e23343a391491caa325216fc4ff0ff2359c156c7711199098e04581790536022c131828780ca0a1a131c51d05161d5439c808b04c60a8423682ad0fe613e44e242ad911a215c54e42a189fe23349d39401111a25145e7426384c611b415091b710ae2a82150c7f91595098e28e828b0eaa1ce427f8891119a2f543fc8d66840b051c04889fb011605e410282a104c6298a150c2b9128a286c51489e112c2288a131c08b04c635e465f8667060e52c4520426394361fe4514420581160a6c1318a63040a0a1e4338cf884c725145208cb114cd081610289df13c60b7c4f44205aaa6477c3aa87570e721e0c46691b70f3e29020a3c147011602443f091e30a320f1c44a837f064605e41008cf92a5a09841028263166a2cc45418881165d098e5e18263119a2a2a131c74d0e6e0892102c08b06fe080413083c7064605e467c87e123c608145568aa7078e225461388811841081614591490fb654b42368538834f22440c8d401179d051e04591e314c602441e3889502f2279c533888114c102460c88091027f29a43838a668123242c0c8808b012226ec40c813f1af20ae4333833529620b8418381a31b5104fe0c88091103226ec28c89a9073204fc0b387590ee6051c3dc8ca8828f20642da8016827f02cc4d4409181160eac04880eb84fa0f4c1a38dcc8123022c1d58147042a0644aa98835065e04fc19a80911456289450d8a0706e21d549a8830b031e1dec3339427055902468ef87590ee61d5439c80b3073e05042da8a49105e282c4f186c703ce098c453957f292222f4102823901220a1c2f585e90b9e069c075413f940627d44f889ef13ba0dc409f421586f611920c8c08b0536051c0c88215047a0a842fb827d0eea456c90f8e2105e632f419bc09311810bce642818f04e24172150c08b028e064410a823d0566478c19a8cc108da02b41508541066e2e62159ca9119a2120c64e423d86f612b210ac2150322051c045823d1af20ae4126866705660cd2170c28507360b82159c2b308da02b49a8854117690ace9a88c7c847b022c10a851d0322051c11e82b3066a4de42f382f3138222bc7f387550e721e4c9d383378e0e2e6a179c28b073e02ac3ac8773108e32f2159c29b1b3e0a844e08e550ff21d5439c87928543224465e423d81160eac9e380bb042a06440a3829b002e) (ReplayFast.packedGroup 6 0x2ac1358ff2827f004c5d3404d8026022c6d18093274e1d1c3a691490e6e356c19082b9066a39540268c4d0e0e313a026c775014e11b45d54017802e022c0d38a632aa6004c09f856112da20740268a08827f005c0d3813f14c5081611e8286834f004c3458a32827f005c09f808b002606442238bc7064227ec0cbc39f0de63354520847114cd06460098a32827f004c3de8a32802f04fc41a833501160eac10a8013002e28244f782270656241419085a30cce28441cf83db1415022e0098d830111005e09f8835066a005caa9804d80260644233890b01160c8402689fa81170eac13e884e809b01343ab871f0eb21dcc28b83ab0026022c19586310cce09840cb810b096211443dc4197948611dc227408b811628ba0c8c5170756004c0c889f313fa089c195863108ee0c842d1866704c214e40f389f50fb60e640d2876d0f8e08e411d84590955064628b89bd0099022e05987b8809b004c72a808b145e089c026408b80264d6c026d1df0641005e00989051465004e0098017032e176c045804d034e06445db41a78116005c0268197034e05bc4d88b79040a082438282731a6235cc5b942098116005c0268197034e05bc4d88b79040a32e45ab83a305bd08166ed862f2746023c1028bff195d08160128c4301d2255c10441a7809a08143828ad7040a022c0268b79034e146c3c4420581162bcc0d3808b009a065c5bc8205197209cc9d387390f2e10b415082af18f616ec4388c98840b022c0268b79034e065c00b94490b9a1464102870515ae024c9d3874d0ed23472102c78915e5069e045804d1361065e026808b026d059e7f38c8d191101360098017177605e4051837f0536527c46a827d009a059c0458cc282cf022c19b8cc4809b022c00b801306fe23542514017802e022c0f1401f95f21bf457d4017802e004c13e83a7003e0a6c0bc88d5065e065c1a28363068e05d40b38335009a069c10291bb22b6041c02f8213120616ec33e81b90741084e8ad921f0536066404585192a2a0aac6be82130e721f7419b8b1b15ee2c5a155c51d014e5454045829b2376456c0838199096604ec08481630eaa1d5c39c878304262b2456a828506160e6c82c8efd038e0b6a109c08b08d21bf410942059c164e948c88976834f54540458ce1089a33f40788285061645e4155818f142d059e00b801304fa05e40cb832f003e0a6c0b385bb2b16163499485790c3a119ca8a808b0536069c5648816834f022c1028cf70dfa33d20b3c16702ea05e40cb801f034d07e628b8538834f11b40fc808b1afa0f5c15081a687af145c4d5846f163507e6a8a808b08da02b40fc87db0fba1f7c8a487390e6e01841098aa513da53c45734167802e007c0bc951501163384226865d040a18bcac583d0802f022c0b3801702f205d42a34167811622a40bc8c5b032e059a00fc08b003e078e0f183d6803f05e400f41a797962f3200fc01f0e0a022c0d3401f88c2007c0cbc01311b60c1c1bd827b002e022c0ba88d504021e9455887f91086065c695446181160f5c246808b1aae022c0098335014605d429b84cd0aca1bf43f28461127a1d1c8a485b508ea161c5f945b5874e23541a2804d068e0cbc13e8903123619cc33e8375279d161e049827d12e5159619a8013074e23541a2804d02ea022c5358bd9274e1d1c8a48c991fce2dca266c175011613322a3cc5b099b2fbc3d286511151123624686fd15e21184a8f86fd0ee224f2246c08b15e6022c2468a6a895b119c99d8464891b145c236878917b1059e5f7851708da1e22009c013002e022c246870502ce24742f089150c5e4d7c2868af30cba33da0b3c48d02ce022c0f1c70503c51236009801702ce123448e85e1122a18bc9af850d195e197456b448d82ce007e04583d68027004c00f8705011630aa216c30905610a8628b8788803f059c60780138116004c00f81918e0a2f6200fc167176e004e00f80130322022c1508705085a376c9af821b0c92175c2d8848d02de2dca246c36d13460c2429a8c98885b004c0b3808b085a0a8400f836d134d0a8600f80130322059c04582a126be086c2eb85b1091a05bc5ab448d9bb619240a08d5b0eaa32e462c853519010a86009816701160a84216c16f11c10a861508805003d0a860b3808b1971082624682ae8027004c3828167176e004c382816704122b5a009c08b17b2022c57981e706da007c045816703e613fc88c809300250826241801e83c732e40d3c70b1a150646045813702cf0a6c104819102ce21bc2e0891d002e18bc4e9808b085a19745628c2e82cf05e40f1820902ea52640c880a306fe007c045829b293e1a845c88c2b155a308459680930a360e8c466818f118203c43a38f5b229204cc0b38ed30192069a0f1c08b0322333a0d3c3c920fe3db430881e31ee50646104837f0536064413f886f0b822474639862f069e0f2c00b832f0116331432e8cf30e0233da0c8c179014612b462a820906fe0a6ca4f801f02ea0cbc0d3819117860a846088a8706163db20c8c01f1ab61d540d384ad0412526404581910282226c54d8c59159506466ad87550e724e9c0c841a7895a08240ba8c552932022c00f949d0fa20984ab981a717862a2c150c36f119a1d343b48bfd1631069e04581a71ab645243ed87570e3e226c54d8ae915d60a8457b8477055a)) (q (ReplayFast.packedGroup 6 0x5c04480bf012a1c145ec807b017e0254382801f009a0194045864d065a24e4483801512d20abc1508af2817f05bc00b4095803e01340098017011200545db8065002a2b5c00f804d0c9a022c03d8015065a25a449c93ad11f21e22044c91d0bc20ea413d93e480cb01ec04a401780f6005c0758064802701ec00b8013011202fc075c70516e502fe009808900c90136026870500f6004c637408b80f61f5400a8a4c803f007c03dc017011601ec00a80bf0026005c0458b3c80f7022c00b833300f502fe4b68d7680f7022c032c017002a2d5a00bc15f002a14dc032807b17ea005c04ac015026d01ee00b8013145a0132032c017003f00540f14017803e11b403d8d790cce005c9ad801500ca21b4157890512da538428e815f002a025429c84fd0fb501ee00f846d002e019400f890512da538400989c50641019600f801700260194338881d064211b44e284fb18c90196009804d0e1631b2026c0150026314a00fc0170a3a050400a8013032225b407580651a960abc190801f073e2414196804d08ee01ec0b293f10eaa1d5c333871f139602fc3858e17134903ae00b819112da0054009890510da0abc00f804d01d60c846bc935b0cce35d459440eb80f600540c8801710da0abc4b68905009a11dc00f851d02820e7c0b287550eae1c7c4e580bf0e16285c1328654817f112c52a407b802a064400b886d055e25b4482804d08ee007c48c851d028214e44d787db067a45243e3878b08aa058a026c01514e21c2c527401f802a0424085810d1651005e009801f12be005c48a891d0bc2136c27c93970642013407f81bd0be61bc42cc861308ce2712026c013003e005c48a84db272e0c841cf84f9002a019415785e1123a257c0268447037a01ec2f9810b0de226bc2cc84670c25005e05f846d01d64e5c26d801f01fe0e148c08d7912be260c2cc82b9088e492c05f87bd0cce0ed40af801701f600942a8955b2636398c30792030ab200cc70c4017802a0abca96813f012a005c3868bac827f0054157952d0a3a057c00a8789002e1c346ae40bf802a03ac15c82af1af2199c00f804d0f7a111c03d839b021602fc9f88cd4817f01ec085839b017d03ae00f801500260c840758d5b0eaa1d9c07f87bd088e134c09f80fb26be00942e6808f1af63634386939917a904fe6ad87550e7200546bd8d6d0e1a363207fc0150026362a075c0130642007c00a804d0f7a111c269807b1caa1d543b380eb01f64d7c01285cd011e03fc5298471149d03fe3869399142903ae00f80130642013422384d30f7a065a05fc04d0f7a54f44d7407b802a291c3868a3e809b00540098a310e1a28e200fc0151359005e28e8539012a1f7456888a11765005600b804d06522f9c00f804d00262f6c04480150c6501360ba801f00262cf200fc017003e0ca45f38017003e2f6c0bc832900260c84269837f002a01341e085e104fe0f2c1a78223011e11b41358722809b0054251401f802e007c4e981790322004c00b837f003e23541908ba31ab61d5439c93a7157d007e00a801318de1c046354017802a004c00b801f17b602246b18b72803f05e400f8015009a02fc55286fd1545013600b804d07760de40098329234e1f2400a807b02ae2dec1908d5b22921f6c26981f904fe01ec219801700260de419491a70f92005425684651206562c32188fa817f005c03d804d002a004c1bc8329234e0c841dd87c902ae2dec6ad87550e72226c37e8d6480f7007c0268013002e0de419491a70642356c3ab87830eb21dcc3aa880d0e7202ac1cf87c909a6147400a8bef04fe1ff41e58695156205e41a6834f0216316c27f8ca704d606945fc82890cde34aa00fc04d0026005c1bc8329234e0c846ad87590ee602ac1cf87c909a6005413381e7112208e40d1817918b6055c00f807b109a2b5203dc3a50f5603fc41f404d802e0054454822709a60de400987c902ae113423b83bb16f6145c04483410eaa45243e087db0a72119c1e889030b76562c24487fe802f005400b817500262d1a00bc015002617541978017009a02fc46d8179064208d46ad84ff0ea5013600a8013009a05e411a404d802a004c00b93a70e8e452404981df18fe11b405682711065005e0098a3c802b05e4045804d002e004c03d87bd1a8a0ca45e3952d002a0c84130813f1786089203dc04d0116004c03d80eb1622158410240eb80f6013400980eb064235e42fb827d197e2eec6018e2102724d5c84840eb802e004c2368d5b22921f6c28e89c5186a2fc4631407b8116004c59e8017002611b403d80eb06420ae463340eb84ce02acaa68abe80f7013400b801308da01ec190827d1806029c2a08abe809b005c04583ab0026013410a80eb044e0cac48283210176168c9c59515034e04fc5408263015e06947f141a7aa2a004c19080170116069c24181ba834f11b415640eb809a0eac10a80131746004c026845d0642005c04580eb09062a12075c013009a1174190801701d6545409fc7531ab503ae0268835066a005c1d580130f4e01ec075832080f7224455f404d802e022c009804d06f20ca45ed811119f20c8415980bb04c2356c055839f0eb21cdc2368d7301b632f40478d5b0eb21dcc1cf80ab04c2079c11c81a30396073c03d86112001013600b808b0026195c6d1804d027e093413f83210176) (q (ReplayFast.packedGroup 6 0x51ac8f1824e8473058c104421f8026338c3818ce684132e3c14090cc82c7004c6918cc70632315a07dc013195a2f244798c5e81eb258c06580d31dd9026e0098a5114260994513408b802632b452d826d183d01ee0098cad18be0c5c671405782f2015a02fc013041232b202bc02310aa03ec1c3817b02de022c11e81e900f6157c13d8917043e026c0ac920300c6015c02f82eb01e901ee11e808b04f605bc011885502c60e1c8ad91bb240608e403d423d811605bc05d4163823e018c26340f588ea272204cc275026d022e009817b28462d3c07a802310aa03ec1c385310cf2058c0458129022a02640ae84dd0982247c8d441638026008c42a80fb02c619e429886cd01ea508c0b7817b028a047c263820b1276131402e862b1b26084c1e786f510ba1aec1c7830716564bb423a813703762d94104c06f1bfd06a6009947482c719e42988121094a497c034808a81eb03ec1c3802310aa058c0f480f50d0206a413d855f122e01ec10f809b02b2082408a9384841309ec1a68298835307a400283ff00e60bac13d855f043d03d607d819100462154106816303d20e1c105893b01ea057414a82b5069a09ec705416382de008c42a80fb070e0514104823d02c604840968129022a0ee404c815d09be225c13184bf035216dc4b7426382c603ec0c8c12f1c2d058e009802310aa03ec0b79423041205ec0b186670d0206449e892ed050e50140dd8262850f004c60a8b5b0b22332a0c8c013144e29e42c889fe82c7004c0118855070e03ec0b79423041208f40bd820b127603d40ae829527a2058c976813700260644131d47d1705064600987170321058e0098a5102c629da07ac0f901ea225a11ec11f00e61c3c2b642098046215407d85310cf20834045812f1715022e262820b127611fc04541e39ce604f207dc17b01f506f646e8b8482af436c35790c681f7508c12780fb02de0e1c0118855028a1be429891e304f617dc46b94c925890436009886881f7004c07d942302de008c42a824f23c651ac09b9405021a055c13681bb83220dac8af4191802631dc650894b0561055e0098c3d0e1230fa086c01302ae2e0207dc01314a229d4a11870914ed008e0bc8013021a05ec011816f002604340bd89ff012a03ec1c18a450216148c52893950376284c0c894db02ca45243ca826f282506ee009810d02f6008c00981bb02f629440b180951a9603ea0ddc191021a05ec1044191821a1af407dc01301f604340bd81bb041103ee08680fb0da61b2c0b7802503c60644147831f111d0646009810d02f605bc0fc829b032206f20f1c10d02f607e414d8095028a45540c881e2821b05ec086423b8d5644d2086c19702f2004c04a810d026e08f437f826304760a1c70880131b062db2143c013072a0a1c6bc93d10cce52c4a1b8bb0850f004c65188ff17d908ee0098263026e043437f823d047602540b78d4b17062c746514263802604dc08686ff047a08ec04a8a4514f2352c6c193971af2284c4ff84e50cce042c3d087810ef630e4317863b245629b211ec013047604dc086809502de1bfc11e935b299a1fc45c1423d80264d6c53c423b802604dc8ff810c84734d0c473410d802608e411d810d14ee004c1cb816f0fe22e02086c013047204340b78b6d002608f4649423b82de004c11c8b5b0476320c11ec01327a2210a11dc013199204360868ddb26be086c32485d70b6214d211cc013021a025411c823b1a524df4009935b108a328211dc095002619c46824239802633243388cca821b043409b82358e0608ae0098d00828f14440a28ddb26be4eac4ca8146821b05bc0098235047204346938ccb17062fb418b94cd286d0436009822b047a004ca35809504764e545b6801307161de46bc8ddb26be15542a486670cc21734a5882e11762023c086422b802608ac5c08cc91a4a2fac1ca8317286d08e60098095070e07a411c8d291bb61784429423d99422e043fc8d248477004c6418cc70ff22d6a11cc387012a05141464235802627fc53b8a7514f208ac3fc8a4484570e2c2888d5f012b05ec04a4227a292370a04ac095032e089600980230427004c53242098026220a102c72903f3004c01141e3802629dc0dec7bd14d906ee44c81a7802622220d1c0130e35065e0098c6883230644009802313fe29d42388a448323004c63a8c4b08e22d0204ac16f0129051e8f581d2812b05ec04a80eb80262db204ac095072a1fc40bd8013028e025407581638dfe29e20a3c095028e03ac0bd8013144e1b1c115890b1489051e0bd8013012a03ac0a381578e122dfa0a3c0eb012a051c00983710e1230f467f80fe828f004c4324141960a051a09fc267176d02fe00980be826f004c65940eb82f6004c0758c24821b09cc46740eb82f603aa07fc26d07264654a1040eb802602541c980eb14ee03fc5c040eb812a03ac0098b6d072603fe5a9942081d7004c04a829b13fe05040758a790d921c0c53a94230076284c07f8a45021619bc1848e2481ff004c50983bb064e0a0447940eb8026508c509826501fe225407540ff8026284c53a831706cd03ae00c8a44817f063c5d8409582f2004c0bd8cb28117171c003889681130464946407b870e02648b3406593ba02bc541404d940602bc59b401f815a0bca00bc8b50e490056057894c802701ec00f804d0026) (ReplayFast.packedGroup 6 0x1e12288c1bb0a1f1bfc0b344ff89ce14fa0e0c4ff1de63f940e08fd889ff13fc77481c31dcd13fe0ed8e1c89fb105c79f44fba0fe43bc79d8f0a8847108c5a644e5a14e070c09844d386865042164d2ff0592128e2bd84a2899b492403393a886b70c7c9f641eb86b607aa25ec98509ba45b225cc3911b8d012e025812911bd12c62848d4c895b00f48f343d987b23c72226cf1d21aa106c86d43d7897223a427b4359aa2225f2160c17713dd08e61b0830b0561081613e820c837b0e7c0558d6f2841069e01d81bc82c7024c579410d86b200041604013834e004c0b181f9088e043200ec01d02fd069e22681a7089a081422681f90471081618881f907ad004e2568205002512b61cc81f902c512ae2ba857b0c39128e02083f4891b157c480837c859f0a4c19682ce89130214241c6ff035111be384822a88db16a493b40138026348a234c01310751196009883688c3004c9f7445d80264f4222ac0132711114600994aa889f004ca34444d802651aa225c01325d910ce0098d3487af004c52243d18026289a1e7c013172d0f060098b328753004c61f43a7802634921ccc01314a10e2e0098c06870f004c56743838026312a1bcc01319250d9e0098c8286c3004c64f435f8026337a1a0c01319e10cfe0098c9a867b004c65d4337802630b2199c0131a1d0cae0098d108653004c68943218026346a18cc01316c90bce0098a8e85d7004c5a042e180262d6a16fc01316fd0b760098cc885b7004c65642b98026331a15ac01318e10ace0098c568563004c63a42ad802631da155c01318f10a660098bea852b004c5e9428980262b6a143c013160d098e0098aec84a3004c561424f80262bd211ec013160508e60098a74841b004c612420980262aca103c013187906ee0098ce48353004c682419d802634a20b7c0131a4d059e0098ce682cb004c66b415d8026296a0acc013183d051e0098bc8822b0454835414583b2073482b4131a182422c0df90fe822b43d40e190a081fb27ac38489e881f7197c31640f981f61c0c07c40fb99d21bfc67540f98e1233b2076c09f24b1033e1ba886b04b5028636786d10279022616c8088811b0d0c964408782721b1202fc17b0066008c42a805f1866004c659801312422b92042c0131a05017e009817b14ca004c0bd8cb30026008c42a8057006605ec0b7805f010e051449f8475272a021436685310cf24e6c1e789850d761b0c01384dd09da0c1c09c81bb165600845b2408580264e5404240878026017c0b7817b0066015c011885514ca004c65985bb010e19e49cd898b123e0834013919305022ce2043c013299a21c4042c085011a37043ca9149010e3234a3e408d80262562042c01303521bfc19f405f802605ec0118855006622dc042805f14b6376c4ab86b9027211d4010405f802622dc042816f02f6008c42a803300ae376c4ab935f0f8a1ae409c8c4308ea173402f8021011e533413a8bc9119e317a042c02310aa00cc098821a807700ec59f8635168900ee31b8b00804b00944db403382f60072012c62f0d46378c89a401d804a093c00e802310aa478c198402580260074183816f00ae008c42a8c4326be023c2e6808d0e5204dc14394cd04ea0efc3cb8767019e1c0c63c819d17d900866ff8021224e107c88540218846554200ec013003a008c42a823d003a0084127801300ae008c42a82b9004a0b7441d820880430074127801300ae008c42a82b900420b7441d8238804b14c436681450cbe143c07e84791bd6123c2bf83cd040d008629886cd028a197c28780fd08f237ac49683e7091e0f346a992fd02b900760b18013004204cc012808f025a00cc6ed935f0b9a18bc02b838b0a2205bc0118855028a02340508085007609841408137050e53341df87950f2e45243b3801d019e03b40e98b6101f103b607683ad01f31c0c04340cf80262fa468e8c74810f004c0b3403b804621540108133004a02340098057218e033c39440219bb64d7c2bc802310aa008407c8129004a49e46f593ab0b7a376c011885526be009493c8deb2756023407c803b0c1e021a01dc0570076008c42a80fb05121fea07cd35f0bae376c2bc838b0a22008c42a8145027603f43b093ab0cc205cc23e820b06be11d42de8087852a098a010d35f0bae0e2c01188550042182c2d98593116e10f4043813b01f20092043c013004621549af80210b6614441c585d702e617fc6a9882d0c16015c0ac8729010e033e132955f04e61bba043cf15218a033c7c34021a6be175c1c5802310aa008430792d1088a164c45b40218026008c42a8021025200940468ddb022a0484984810900ae00ec1c585110d9605bc0a2814708f2227c45d8085010e0d8427b838f0a2a0a64a7482652abe05948a487950e521c0c6e08be8828f008c42a80210252009445b844101f312f40a3408d8a6225240a34021a6be175c6ed857900ae00ec1c58511004621540a2813b01f2056407e8d5927561984222844102e6189430783ff0416008415581ef01da023412883a08557009c14c42a181923fb204dc013177a063c62b40278136004c013416782ce2e0a14dc013163d0076009877b0ece28dc00e8a128533416478a81db21910a566ff90f5084243a2146c2cb1b290a2608f91a8850f004c5d2426580262ef41388a5084c7004c10f8cac847b))))) (q (q (q (ReplayFast.packedGroup 6 0xd1443c402ba6be35ac013949d0c3218542dd802b263e01c401386150b6216dc28492a9230218fc35c86b3068a0d0c1a3813d05fe0bf412d803f02d101c6051821304ca01c2015d34f08e9009e369802b017e22546b580270b62181c10d949d0136176c63985c90bf9026e1098265263e028c038c5cf032e3dac193809b062a3e1a013c6d3005602fc01385dd0bae14d2013c1e10da600ac05f8d6b004e1b2c9af8871064e1b14361864904024cd416c81650b92108c03880570712245426d817f075e039495e84b280e3009c01586d3017e35ac0f0861d064e1b1432488710d864cd444a8261040205942118281262e08140ba880f053606a4038829483c31b4c01580bf1a76009c0f0832715f9078601586d3017e078432483270d8907862d086d3005602fc69d802703c21874103863f040204f411386c3064a0a041c4891509c608e46e882e705c6481a11ccdfb1d91089e3408dfb0ffd081e013861d0da600ac05f891d0d76563c16c85f105010786369802b017e175c38c82d91a7100ae11386030bae17741038027090a4d3c2f3823911864a1c1f6823d005608040be85090a7e14bc05d817b171e0872015c4230a1214fc29785bf090a1e346ed802b0d761b140518215055e0b6409a8c8b03c2256c2928b6283c3406c7b181e11da108f61138207047a1b6c043423d840e142431394a48473089c11c87310c9618fc2b681d28473089c2ee8207004e12142218445254a1c64002863f22c2202ca954227a55208046ee8207004e18749a78280840f009c284853f0a5e12149a785bb0b6217fc30388c3250e086c9548ddd04021acc8e282af01762e3c10e812d040d087605183d918ba2962103cb8f0239009e300935f0da6009c05f934f08e637a410a850923020d24a2482070c920fb46ee82011b3618143048227250e465c2d0852b0f8a17f49de84b5171e2ce2013c2070c920804300935f28921814304949d004e4d3c2398de907da085410e8227971e0f9210ec7d1250d08562c68bc4804f081c32486090c024d7ca4e82011b36181429a85c918e6009c104c5cf01463e32103c6010da64aa405f81e5864e24e40f242018c92238a0f2d2a908e906f613d84730b7638bc51a8dbd1a424fca0d9c17b15c506c61b483bb02ca336466d8c1d04da02ac3818cdd0a5a4d3c5e281e70362322c8f1801b055e179c0de41b1872a0c4416b8e80834b2b8c5b18d3719160da40d28a1f044e477a0d2cd3719160da460e91df22921e5425c418d8c924aa2088c3f11f420fba048c37f0401015e109817906f609fc10080bf0da605d402b81f90a0a06340d281b10756044412682bd07a60c1c19e80bb17ee0f041598207278e0a143fc800d1a9e0cd40488573099106c60c6837b04fe08041b7822b11aa08320d2c37b04fe08041c588d5049a0dbc1b0418d86f609fc100837906f609fc100818d086605d41b78229017e015c1bb81f908a209ac0d2930b0366027c10e81e5069e08540b782b104721cb20d2c1a504d60dec13f8201031a05d41b7822903f206c417582df06160cbc847418d87560dec13f8201045205d49e38379045202ec13f8e0080af0dec13f820102ea084c0fc818d00ae0a1c1c383ab049a02ec9e38e0104110636373837b04fe080405f817503f2015c1b782f3070e08f419788d5042a08241a6834f1b4e1d543bd880d031a093c1cc86670b210636128837104fe18ec28085cd25ba063461843998d864a146e7436f817e1bec0d44337a802204428043138616210a11ac23518d6251c1ca8cf30c7600cc4a78b08846b05f423440fb82421a1c14b923901f5075e28782da817f021410981f9017e0e242f0805703ae09fc4378bbb18e6050c1a78215079604d411a8313070e08240d29094862708d41598379034a0f4480b4235846a09ac159c38b040e0cdc5fb423584d608220ebc213010a07e405f81d704c20e640f48c7283eb07d4159836904a107d61b2836f0511075e109808503f202fc02b8379026e098c0cb83911ac237d41a040bf83f202fc0eb805f04ca065c05185cf052a2304959931f281a52e20ebc29503f202fc0bc85cf01460dfca4f88c1032d02fe13081f90bd602fc14093dd03f2065c2e78295026e098c0d4844f119e35842e68341289208d205fc1f90bd61b2c1bf827d040a527ca2e817507920f0c05f81b3036a003c00885550aa607d205fc5cf014602fc7b481a506f102fe14d80ab017e06947bd8f4f03ae076418995191daa3e0c11c85bb096517ae0bc805e817f02fc1c1433d815a02bc1e042e185c20acc14494d3067917a604682548bab36f41ba899e84cb09d413245cf8b460a522e3d1771c45170613d918e89fb366493f4423aa26108c27e8f368a9f15342a745b583f2017a2d1c2130126098a0b1c16314d5163652c809315c5161e23985bb08761b0c8b092828adb16ec23985a10b3e26fc4ea45658aa2231a2b0ccb70abf1bec65c4559976e024c56b455191a60104ac64541a04215048124547ab5e3ec21f2d0db07ca43522a0c413203d14e69b180c51dbd14de2d885b70141144628882da8a3b140c669433792c20cda28dc44b0a060d0215cc2b305120d9c19e89610571112e1b4815307a3065c07883408733112c1cc826907a1086601b82188a331c4c1f780370275145e87490f1083a43d228ac7cf0f32) (ReplayFast.packedGroup 6 0x2fa045c17d00e211940c7815d04e201ec571809306e605d418c820507860a0c0f380ab0eca452471b8da702cd01ee0bc802b02f60b6a038c057028d00ae03881b314b2022c66c802b0e12336a015c02b01163374038814d00f61b4c9a785bf036208546f480a516c5022e04d808b00e201ec0bb81a481df14b425e409d8bb217bc30c407b80f6026e0158cdc80f737dc038402b8dfe01ec37380f900f601c45b3807b14ba1a741cb8c8d22921e545a4802b18c1022e0bd807080f7002c3818cd880e305740fc83bb00be11940ae8ae300e209cc03d808b0376002c05f8cd9078e08cc1af408b80f62b8c0ae807104e6119471f87090e7233643cb842d1916022c1c9935b02b1022e0ae807104e611945718e3f0e721e5c2168c8b0e12336428286c700f6024c6e080ef26b6079c0ac407b8776022c288407180e206ec03d808b8016087a03dc0710376051c571809b07760274045846506ca05740fc800b122a01ec27c850d2442112a04ec15d03f2115c6a3409b87260e540ac8d83063101c61dd86d300e20e441cb8393072a322c0b381590b8e0c62038cae30e1233640a3807119160eec48581d680e311943848cd906ca05741dd830900e20abc2878d4b02b2022c07f83bf06321e5498a877f0cce1f3a038c46512ce0d7c3848cd9077624840eb404b80961a7c11d404ba2661a9489e40458016198a015c4650dfe33643c68cda8053137494b40278a561c72005c6d3005602fc2848029008a002c2d886b724624aa4370860b03a6027429f400b808a0cbc01486d3005602fc9a7878d02f604e409a80a30016012c03880270136559c8cb8115023203c45658abf029e18bc154848725524db483a414f9536053c56b818f04e2224a0a7c9e504de133a078c0f102871b64519411981ca298208acedf1f62073c59240278da600ac05f80290016012c0138d8f269e05ec0518045026a04e43c682151ec23b7c7da8fb112b6073c3748f811f72169c35a86730113074c954400b8da600ac05f934f02f6028c022812f065e00a40bb82af0016322c10a8b6302163d9a005c6d3005602fc2848045065e4d3c0bd80a3022a04d409c802902ee0224461864b1b66512400584a106860d1c3079335228a1134002915b1c162e3a044c5090d9601c401095670a7610142aa8553011104561a48277230101c61f6951103190116369802b017e05dc9a7878d004e05ec022931f022a182c3088071028602ec05190bb07be2e4208ac6d3005602fc0bd934f014601142d885b702fa00a428481770f1a009c242853f11860abc20284e707da04540e9860d0c7e095c370866706860d1c9e780bb171e08740998f8d02ca25ec0f241158a124aa48c0863f068e24ca022c6d3005602fc0bd817d005205dc9a7878d004e512c8b086c50d86192405183ed02da04540968119055e25942eb803f0336011208cc4a7114a38240a741158da600ac05f86c30d8a19240b68029289604641f6853b02f64d3c05184670cce45840be81770f1a009c0d782af266a229408a813b00da05a430783a082d31b4c05f8509269e460430a836304c205a40f0854703ca31041cd83da83cb03946328a431b7e293a0f0c1650a8d05a6645821502d21d1c3a691490e6e395406e89f8822b04cc9d99567022906be01486d3005602fc284878d004e259433e85d723020d1c2e584ed098649fc4bc416d92be0e720b2cbc313f5053e9ce867e82331b4c01580bf0d8a19249a7878d033600a4369802b017e1b14324944b07da1b0c242933522c216fc452817d0f1a045428b880f13ae07640df90b3082242b208acc8b022a0c2c1878c5080531b4c01580bf0a124d3c01384730b76212c24286130bae0464a2586c50d862bf40148586823312143c6813926da110c928950681cb2ba40498bce8137409477a8421203d0226203800f0022053a038c6d3005602fc28480270c1616c430891810686116a015c02b0bae177429a80710a1200ac30585b103a64a5c445407180e20c9401585dd0bae0b64a15949c80e301c46b5805e80e305fc6b5802b0bc20c9c2eb85dd075e0464044892303a606bc9b6828100e100ae19380270056178c072891509be39cc09e85b109a900ae01581650c92026c29a4165804e026c0f286128057009c04d86130056059436f86dd068e36e20b2c02702ca137c2e581f126be142410984dd007e154c2a5809b0c26028ca248d6b02da066c2e7832702ea02ec19e8f531e9a07647ac4165804e00fc2a9809b0c264d7ca248d6b23024e0c1a385cb09da05940b6c47502da05fc0998119252a1d220b6c47502da07840bf81191c1d0786a688871231905b6220957102fe0c9c08c821882cb009c8c093830136184c015935f289235ac44a847302c905a6571851d02a905962a583ed068e172c273803f03360c9c140834706860d1413086c30d02499c1578165048e05a417d41658146097c17c816d03c2059410a8a6b2ace04cc2a0820107460e5c4fb420193ce28cc0788a4f1ac20c54129906a83c3028c0b2821517860fe4056900882cb3ec47cc81d91ee1026e072802b26be009c2db86110b6204f40b28281013621ac28484ff0b9505962db85b101ca04f401580272706563c13e83c3064a137c35982fd06aa172a072c63f1116137436e409b85020eb40f885cb09be1b748c086b90d66)) (q (ReplayFast.packedGroup 6 0x24bc1598a350a5604bc2464097812e032c06880c301ae0c648b18f56812f030c04b80d7063209848b186f68187025c06b826115b2034c0688ede812f025c18c827101ae098406186050c16559405d9425029e02345e040cd819a55947cf92df03a9030e06181ed02a603820f6c0c303da4984a9941ed81c23cc41038f3683ab08547d24153819a08f47cf40e19f62033479f409784e2053c18c9163027209c406b80c3012e098407086010c1607540a98ec1022d075630591632a163eec40a837b06e1038604c934f0632458c09c82610442542c01a8fbb00ee0e2c008837b0a7614f40998371044209041c0822306aa07b46a081eb05fe188c24085b101c1030e061814f23660984110914522b64b020a9c8e706861702061c2610092053c8d98220812f054c06b95650186025c13880991f764bdc40485a7136a04b41578b0b03aa24aa061c0970132141c13880c307060abc24e812909e50e0e1388479055e030e04b815301ae0264138817b063209841c180c306f609641c58de88707035c1c181392ac90e2e40a81e90bd10e0e08a8382812f054c06b809904e20c641309261012e0dec1c58479246656046a7438b813209c406b8153012e2e3c18c837b24c2141c130849d09364c14110860b0266353a04bd2610a0e098404b8ded1b420964007852b08f226443c793bd0627112425d4153814e02641388319017637dc1c58275072232dc65c8b57190214141bb80610eaa1ce40a986fb01d232d4951866508f2314c18982ae872305ec56b438ba69e053a06bc09902f60c643a880d687131ad419840d7813205ec07680d6870f027c03b43839fbe07147fd4371a00e4024103900c81af0dc404c827102f60c6404f837b018e09846f68f2527c6028c0f480d71c160d0c7988f37040e3cfc302860b032651021bdc27511690dc604c817b1de2034c805809f06db0db41b7d007047a0854806875f20110db697792570a9246a4806821f2011035e0f480d7013e0d0c7054365823e41521b1cfb1052b3e7c1038fa484e305f404cc09900ae09c414a435f804621521aec64703750d666d885ef00350c96192827504e20d641ae8639269e2e821aed34f177d0d661388275269e2ee2192c275128d0ad617582b5070611dc3da431982ee09d40ba8136861700a427942ffa82e15545cf42fd845e08de1dd87030e1208dc0d48085017e0894a1191e3078e065c13182af11020d0211bc177269e1c245348b7102f62f443818d0b1bee30a464691490f2a22aa117c295141e08dc3ca91490e062f646fb8b91045e0e4c7584237852a1c0c5ec82371bee2e441c982fd077e05ec69742fd8e122f5c3818bd906220c5c5d78447174508de6fb94f4845f05dc58c422d846e08bc118822d206108be7e1822f1f9908de8169037046e3f12179d03b21da12a487e42b18562448a173c47309090a0e0c7827f82fa084a102c6c30ffe08e44ec899883cf01bc11d8980831f05f40fc85eb040a02bc13f817d052a07e40cb836d031e079c13085cf04c60a0c3b2876b22921db48a3884d237a4cb41bc81a9068205d41e391e301d6508419a420582fa0812159c6c50d860acc30d42e38216471c6dd42dfa42245b216dc27b011a170216bc5d90a690af62f885f506ea158c37242b38c4237e2158c7ef227905260a581490e910a8601b81108537006c925427d89ba24ec99584f284e709645c74269806e01641f74265a24644b4101911080b3141c02c425daa024a54198416d8a5605b499f4257991a0bca129c40f0b5d093e20783e2849b103c1fd402b884a00aa11ec421005501be037802a847711ac0154233883e00aa113c41d0055087e20d802a843b1064015421b882e00aa10ac4150055081e209802a8407104401542018b5a00aa0fec27b0ba907ae1ae81ea83e707cca9741fba6020d620f8c2690f0907961a28d1e83c313d41e241418a1a050204ac2290129075eabe87d2821b0d2c08641bb896208920d9c61f044906c63c68224835f09cc11941a58142263a0cdc0a10ba106460c887030e12342a0c8cd090dfe341a0c6d2332b0200820c2c5751bf905b628388eb08f256342d2849d235200149a640ef855e061419a404d80560f648e2844c803f007c0264045808a0634130816d04ba0d3c1a1939b1b1e21b441a867901de181430086bb271e2e3a033c09f24f501160b68d8f0a62019c29f86050cf21b0c097886d124205b433c86bb0a62019c29f939b1b1e34dc0b184c7008a462446286090b0247a20c6c16d1096019e0b68d8f0a6219e426e893b0982019c0c8927a82db1b040b6418b88c6134422f416d906a05fc436883500bd05a691c847913a102e68c080b90db9059e15793830669058e339890080d316a4034818a81eb03d44b182a11e29056e0ad80a282bb058c5ec414382862afa04dd32f0136515c7a9415984e654fa0a7c27104ea2eda0a6c47924ba13da0a3c1c9132e28020a0c6451d2d00860108445005504561fc802a81f3050453140f1899603c47b781fd1f5103c60fd81ff20f502ae0558a7f14f61c0c52a40ab815629f437f8a5281571bec3848a56813703240628ed88117110c211802a80f7248c0674071aace00ae0158cab011605f40ba831908ca0574038809b031e09c403d8ae301260dcc6c887470e9a45243b48e1f0405026e0be81bb0122) (q (ReplayFast.packedGroup 6 0x65c024801902ba0264526870302aa057e37f8a68809302b40518197013203646f48a4d141e0124308826f02bd012606c817f09fa1854024819c82ff065c04c801901b2183c0d1818b07ee04540bf8a6310560d94963418b8272062c963805d1f2a3e9c0e68f7c831704e40c59233265649fc29585550a921b0c29e812d247202e405541a3a32e4a2401b819d82fe062e14a8fa682ff11647d182071f79057e27e8daf1f2105569a7800b236d02ce0598a1a813305f40cb4019803237dc0cb40578732072200cc01902f6015a04ac70914d1015e06c809501320abc08a80191166015c056815f0176402204cd1e3008a015c06c8527013232348a4879502aa309c6008311053a08dc0bf415584da079a09fc5091b49026604a8099181e02b429380950032119c1cf8cb7269e04fc2ac863c8133025456b809506ee141460780ad0a4e00648f18045012a057c05d852d01b2477c0f68755176e32d439c8155011e02640c5931323361a2434186050bde04f490c8c3b0661062e2968343069e02344dc85d90c021b8c37840998a4e09840f34057812a006429680990bce1bc400d8667149a28844f3805714820da443f417994d206c4533409988ce025406c8098817f148c1714099949a288402b91df11921d645078721031604545318045046e299a04ac17d0031015e0598a208033084c04c821303f217ac06c821308ce098c9358057015a00648ac83cf0a4e079a00cc213015a036400c8467017e0f1c8f1829907520c842938267073e02540f8826282df182c16b41378702483c111861506aa16c4011408583d223d412a405f8432038a011ce830349004e112821300be098c04c8023026e004c15583292802358418a874b06721df46f0917902de002c0ce4013826e0894109805f03ea098c04c8397010a002c00983bf0f2e1ce428d40858dfe0212011c02303460d7c0d440198426008c0bc86d300320ab6141809903f211a43e5402383460ae200cc213013205d411281790da6068c19a802306be242c13182ad056a0064451833e856b05d411281790da6068c19a811505690ab65b488a305d5008e48581790da6068c19a8175055a0d9c01182e0855b05e436981a3066a0a0c3ae8405041105e605f890b032e02fc19981a306c20cac19a82dd074e11dc141831d08aa0ab4477817904c50d863c883610c06024409b4361a6be03aa19ec65f22450cce0d183bb057303ac01182ae8347068c8f180be8347089436981a3008a14c49cb82830cbe11a40ba82130176026419e8ff68347478c02285eb04c6068c15c83330e12259c1b043338e120cca0bac1750783089402f80ea875f139483843ab9e2e3c641038f1e82b3267452b413f82b204fa1d1c17b044a17aa1d0d129221a080c88f439d9a0e08dc65b401595fe1bec00a439b9e5243a410a90ec8733005438488b48727444489182151e890e468828f39042a445a0eac1d521a90e0e0bf8bb686f737f424a85491162003c8d44379995e140c56b43419e82087488f42ffa66a4a1c98e907885fb44c488f821f1e810a262959261126e13ca143cf4104d7443411e913084af3d048868215223d08ae119910c82ff08bc5ea4033806604963408121127500ce8f1820d09b613740198121098604940bf850904561d7c04f80ab00de14e4778422b89ba136c09092e1098504962998124841b089428384dd0242136c262853d063e14641068021098608ac8cb82ba84570c7c3408911051e08aa128d0d121b208cc78e422b86862e7a106c225024209f2104c11521a907de141809083e3024c31e41ed9b9244620eacf1d042a43420d7d0db21a2081c86a419781b211d2075c213035202641128263035e02fc22e92b7026e065c1bc842d0f2a1e5c8a48739191a233407581f1041a1bfc1288514835f06a40d7890b0016122409b41af835208941098461032e07b405f813704c6021411581d5035e0f1c1a041ed88de04da0eac13705fa08aa0d4c2830426026402b820881b30364239805703aa0a0c0bc820881b311cc0f681d508e608940fa81f7060e04dc06c8257077e0e541cb80eb1b0606a212bc47303aa07dc06c8263026e089410987950f2e452439c8c8d0a3603ac0f88d91017e021419383c708c107c604785cf11da095c04240d9826e08940fa821308ce036410681f10b4602bc3ca82fd229208ac8ef800b064e03ac04283790dfe21fc128c76f035107de239813708e607dc2d1822503aa065c13182fd0456002c042817f04a2083412bcd8309050946005808507261bfc6b081a909ae0d020fbc473026e11cc1128197062a07dc05181d51f0e11cc0bf8609014a1224005846083ef11cc0ea846703ee036609b82250426094439b80d9015e0832128c79b03e3065c0f8820c83ef11cc0ea82250426119c0f4827b03ee036439987350e6e452439c879b04a220cc04281370cb2146a128c28904a2095c5a48d83072e0a1a0fbc27b03d211cc0fb80a710c204dc17e81a904561bfc005808483db16d410941e386fa078a0eac4730132084a0dec48f2a09054e546912e81c3404c7e584a92011035e17c8b5481a74b7c302825881a31b148a7818511a5030e13880c304ea09ac60740c384ea0c641388b57013209c404b8df708e6098465c814f0a520e8c0ef934f0eb632dc40d86fb196a16ec6de81bd107a) (ReplayFast.packedGroup 6 0x3d141199110856b06c4a8b40e581ca46dc31c814285670ff496842ad8362123a155c5a529e60092150d0ed21e2080c874421ba1aa436410190d081d703ac88291030436442a075c0eb222e081c89340eb8406089c88e406380c603aa00ec01d01d505560aa80ea853b460c0754289851203aa14cc2a101d50a5682a80ea851f0c2c075428d86b203aa142c2e701d509fe16f80ea84fb13cc075405980b203aa134c26901d5034606880ea84df4a8c075406980d203aa0b6c16d01d5099e6e280ea805300a40754111822203aa131c56501d5009e01380ea84ab35a40754237890a03aa11ac89d01d5089626c80ea805f00bc0754223916603aa109d2a901d508361d980ea83f3202c07541f79bee03aa0b0c16101d507d64da80ea83e316fc07541e79bd203aa0f0d58d01d507269a780ea8377484407541b3a3b603aa0d8c52b01d506b628380ea835314b4075417d82fa03aa0bbc17701d5069629f80ea834714f4075419d8a7603aa0cdc50b01d5066628480ea832f434411e8f1c831f10dc075417f8b360a320bdc0eb0a0e23f20bcc5d301d505d60a7809482d703ac98980aa829701749524071888201c20a2c3b50bf104fe86381bf212903ae1d180ea82634d0c6f3861c81ef03643bb40ef8a3e0182071c23b0a8502269a38d9080c711fc279405f875e05140984039971e0942019d05d21ca076486640158322158465a4013802a00cc23a8013024223ac82a85512656068c8cb88d302d6159200ac121127e004c0198197002a04e428984c70d1e04cc0bc817d23c60d441508089007206444a34039824204e42898033002624fc87d803921c218448889123040e44ca01cc3bd196a1ac4899824103a2421200ac015006614f40be81770746004c49f812100c600e402f80e3235a184430591c5009a4aa400e839281c7478c07191a90d1e38340259355015602440378f4481c701c497f950680bf0bb445640398a56048409d803901c613cc03884ed09de017a071d19710c646a201cc121027614ac0bb91e30066004c1a8893f235a13cc26384ed09de1a3c07180890c2200e48ad80ab2aca0132031c015006614f40be852b23c6004c49f8121063e0d6c0dd891101ee02ac8d4814b09e6131ca9c84ed00e21814308860b007e01340cd887b029d00560be81770746478c009893f0242018c09a94d1037606b405d80ab002a064465a4015802a4042031c00502fa05dc1d191e30066004c1a8893f06b6018c6f386110c16027c11092a90c2202ac0a7806f1e39018e00283ef02fa0e8c03891970806018c04f8089015601bc077950703323bc4960959304f6007a077c37d0c1e4dd40a7881e80670484077813f0a5605ec21b8027061614fc347932b041a46a4019800529a20444010413f878203be8f1801306a224fc09083a5064605f4077847905060f2c94f8db7232e1f8c26d849b093e12ac6fe40ef842607dc1564091926a08d40d3401d864a24d2009c93f027e05d4009831f06460072009c13f127e03bc1098013031e0894048865e81df04fc0ba893f024205fc8cb84c7267e1a1c34784db01de36941bf849282ff04fc0908dd306021a1c347817f267e136c6d2893f01df048499f84db0d0e11e411282e927c203bc24e417f82420c04347868706ae374c49f85130276040c24b81a50d96078425d413f927e0484295819d02fe48e499f86870d1e465c8d48005034604ec0818dd3027e0696a5093e10cfd068e23c813500b105fe0ce893f024205fc18f92f9275648c40d184c7031201c20d1c65f0a124eac97c852b232e068c2628e0d08fa25748c041a3a352003c28486cb02e60d24189417f833a24fc090813b02f61d840bf8071232e0c0434791a929a20afc33f417f834605fc305830a82ff465c3af859b06025344343817f186d068e29581a3232e1d7c18094d1230630da0d1c573098e130c3438c3709ba02e20cec52b127e048413e853f0272144c26390550d0e06740d1890d0c1602e20d1c19d024204e428984c70d1e1a1c82a817b0a5609f429f81770a3204fc9a783450686028c17d93c522c60d8c0aa8165009248620cec1210a5604e428984c309e213bc27684c70d0e41540be817b026605dc49f8c37037a197c147941706860e0415d80a322c602540a781af252606740d18f56833b2f0c8db80ad243105fe1c2813e82f30c7c0998d87058e0d0c7dd82ba81df04cc03840bf948628bc19b8a48812b025413f8a4c812b02fc51980950dfe1c0c0bc4095817e28cc1098a6b01de34dc1d88a6703660252077ca6b033a03ba05fc0bf033a279a05fc27f149a05fc05f8a610e0622044b08a6b14c6478c52040bf82fe09fc526870914d21c0c53580bf078e29020bfca6702fe002c534417f94ce05fc535827f25f505fe1098d3702f603be52089e7017f05fc4fd8019042602fc2df8a68817f09fc526836902fe084c6fb8a2113f60e7c3848a67008a02fc077418b925e0aca04cc27f141a28540c5827f0132298c50a82130a12283429581770a7e27bc3818019143106760bd82128133026413f8a0c8133285404c818b8e12285a0bfc1770425026604c8a09142a0e1410985090e061ef450c8a1112be111c4428a0b08e227ba04cca1504260c5c0bd8099141619b414294af0581026654d8a150e121c0c4408a1714320f1c5084049815a)))) (q (q (ReplayFast.packedGroup 6 0x48c3a48727075a10c40a483a30362056c0a2810589be0692079cf9921e2069c7ff405b825a2dd4099812300261d240a482cd00b6020c1378139074605f425384c704fa497c9e285a705ee0bc427684ef028a041407990ed203a014c2c780df030348d4126414583de20c412d820f014504160f78247206a05d49838841003a197c82440f383de01e402d80f3009e014c804824721aa05d49838841003a0cf2079c2cd01ce40842c7824d0f5a45fc079856f202903ce465814481cf00b406f810f0e821d0c39e87110f5e03cc2a28181049a41dc4939122810704b409c8133094e43a481e901f01be039c0d58b750026020c881810500a6443c087858f0e861ebc1264105835620040824083825a06ac5ba8013010610c4217880108da011c30b41ab825a04e487480e70266407c81e80df02fa129c8558051021e1d143b18c47081240f402884c704fa440c2cc84ed08fa16540e281ab037e434411490750502181c2bb81e281cf40f416682d116ea42aa041c13921d2020c21780132a16498483a81bf2155020e082812d207a401c027813921d204cc1d18047220a020c0d38f9e8107443c886805d1ce2407c81e8e6d094e00c4051929100ee442c2b38589038e444c25a80e7037a1c9c93082f705e2048c1078082838f1aa41298908820b401c09c90e902fa071c0188227048a4a448858105022d094e3a281258fea094a082c6b1039a42ac930929321a204940824245825a0a3a113c031027243a411390ab039a0714885861121a1089e02d80d900ed071e7cf81a7220a0364096813921d2004c3028b75188d06f60e690aa834f031404a415b88da185a0a2c0d9087504c61ca80ad0a4e0f5208cc007001e01da08bc1b1034904161de8cb4814332540508cb480bf13b402f40e59f621ac47cc40a195de33cc683896718d5027618b8aba81272cf45b48b57169636b454540399e66071c857400d8126166c2de800d027204cc403400d802600344e78039025e009a01cc8070252009a006c5730aea0ae4009809324c215dc2cd81b103ee05dc01c81452aba1ab48cd81470596181c00640398362069427181f70aee15cc2ba8047026a540ca73919b0c0e208c01c4093813a024c403812f051d024e04e818f008e06c411b8093034a00a414784df098204bc61b86e31a822502049c09d0126063c05080e50b3216f2072c1b101c9028611b81b10b660774097812d087a0284072c0290981028661b92ff058d0276094828e81270484147405f83624cac2134047812a027402380a10c1a017c3628237025a06c431781a5004e0a3c2d2848d09f20984036817702fa17341d180e515e22dc465b8bd706d2024c05689da81cb011407280fb820a057437f855881cb2b5c05fc6ff15e5017e023809d025a009c6868133037a09bc11b80a102fa0a7c163805f18d631b43848c5280bf027409980471a1a028411b81bd04de04b4013829f058e05f42e683a300be02fc8f180aa80bf0e8c11b817d013a04cc0238d0d014206f4137812d004e0a7c163828f0b4a06c40d284e309c2137c306826100da05dc08c811701f6478c091837d0e92056c1c6828110620914053813100be069c31c863701ca03bc68b4117858e4bdc08b81318122017a08bc1170c6e017a08bc11721f618e467a4119844e024431c863719e9011e04e812d008e03f6204828e817f046407e8935017e36b4537411994a6279421f8a3e822f045c6528317190d045e18683091999011e04e8133037a09bc0508293051201d413b812d046e009c4978047027a179408c862925ee045c1c094de822f04c408b4047813a028413b857d008e478c97b8116808f177c1d1823702fa027409981bd04de0284149812d004e0a7c2be82c7071a06c40d284e1051209dc2e68047139e2734091874903de1fa408b429f8af24612149c6c50af2062a137c47904dd0a2604e812d03620d4c0d24277813a04b413b8026844f44b48998227222109de04e812d0b4a0a3a0dec09d036200dc2bd80d78376069204ec09d01ae063ca8840d7813a02840d881bd0c1a10a40c7802904fa130497f811f0242035caa141bd813a02840c7802909464bfc09d8121051219fa04ec0210c1a02744d085bb04a2030c04a4145a1e243a41198f28813b08dc0be80210bfe15c41d18177013a05142ec899300290516010860d046e09da04ec0210bfe18342b8823702fa0e8c0558993013a051208cc1210d0e009a050c17702fa0e8c09c812f046e0afc1598119014215c430681bd06fa09dc0558145828a2e3c0518f8d236e29a43848a4c84ef028c62e80bb03c307dc00a41bd856a0052050c139025e0afc15980210af602840458119046e04d40bb817d074606c414f831f24c20a4c05193c90bca377c13b87190b8617140de81e129ce0fd48ad825f050224ba149c1b106fa0e0423e82b505261314a2f81e105910a7e09c812f057e0acc010857b0142046411b817d074606c419880fb06fa04f4051838d0b8a09dc1728026823304e409782bf056608dc09a8177074606c41f08161064e0cb40b185bb091a0a7c9b692610042028c401915b0af61c6416080a31c0613ec0e0845305ae29a40a1863b02310b5e7de8ee303b63dd2160c4fb0382031406481c39dc23b4c0e18ed4857f04e415f818f2a22008215fc12f0ae24a6c01342b9a25a) (q (ReplayFast.packedGroup 6 0x84016813b024212dc0128041008624dc33f402581b2022c25f84b7004208dc0d8857f0b060f9c49c8025058e024449b8e02808306c406c80d6805b03640008021008200a401640419ab224e2016c1290362131400080d90042063c02092d107ea152c08991e3005a013c2fe824901b2011c30e404f81b2013a016d1e3008e0e8c01685208227000406c8021031e4bfc4e781f70d1a19fa06fc57f01b226640c48621230a257c11b869080ff3edc3558fb0807b044c04592510042102c0be869d0746012c1579571047200f42d094f3275600bc0e4831f0232048c0ae80df00fd048e7c28ee5039e3f0208cc66904f1044e0458021081605f497f869d004a55c42bf8d590472086447882ab0b424eac0bb81c9046a186c1c281b71c1213ac67d8280822305940f3410f86ba0a72086c47b0c42099a043c0371056479c1f8864f010d03f619d827b04be0e3417740f99aa23a8c11e8e6c81e70b1416383812631039e0cc890c8073025c0738039043a44a201cc039012e0d0488d40f1844203c404c40e7812e00e41a08f3c812f00e417e803904ae025c977817d236618441ef82210705038e0ae80df8e06156204bd2ef1f66037c3599139030a409c35b90f7054e1a741d192ef0c2246cc8e28221012d037e01c911f030a409c9778fb322761a740d191b3238a420c0fa81670952411409790f705460e8c04b86110441025e8db8665028500e601c83dd050e56040d8859b05961d7c01c8095012e037c30892c081bf1d7c1d1809e812f037c0d2809726c5037e1ee822b1e810276303801703c60a0204bc19b013d00e604b80df013a3aa48cb80a1222a08ac88486110072434a050c8d9036202840888007000a46a443a854907da123c13140df9d7639dc2ba85fa813b025c7998f490aea166c39783f0812f025c04e8f32816315fc6f983f1000e001446c8875055902a62d29335014246a40028110813b16ac8d9919702e1025e04e809681430dec389409da366076c84140978b5609aa049c3350332059a042d1970109017e890805f221d020e86d8f1d043e435201fc03f21d901e60cb90da80ef47141f6882b07de1524397808a80c708ec04a40518722014479882031e6d017e10a8f4280bb05f4157405580aa0a0c2cc8611005205e415781152249016e13d814680ab0a0c2cc8611005205e42cb802f0b62167402a82af027204b41808153047603e202ac5990c2200a40bc85970b3a0a0c157802f00a6015488b91210dd208ec53540558952087482090b5025e072c8784053822a3cda028c391043a08cc881403fa1ea081c874402d875a044c15d8106802f04f41ba8bfa800300040998299025a00040018435051d000e01b805d085601da000c12d027205dc04180170006014c0168001040e00fc16890f50c0a458c87c84591ffd00fe81d90430c22071481a4001805a04e409680010006014c01f801700aa0b446ec8dd700a240fa02ac02d027204b4000800300a600fc00b8e531ca20144876402d80a6000c00b8083025a04e409984a7085e10e4031874900f200b481f82d121d900b60c180550b2a09343d6802d05a2016a016d01d207600b406f871080a7005c0008083025a04e4253902f2142017c2178439216242e42c580530ad21ac412687b10249017e000800302724284096902f05aa42f470a8e13059a005c04180512162081c85c8611212a025c04a405183460142001c0170002020c0968139026605dc2538003203240bc85080df00be004c05090b9040e42c4a8581d920a1017e2178439216242e42c580530301000e00b812d0272000c81d805f0872016a02fc017025a000c09c903b000205dc00980a100b70734821405180be12ea001c183002e00040418133027205dc0be84a700a202740098093000602848b1805b015202c44fa40cb8a4e038a050c6110c0a458c12c90bb1801024e80e80930c2232041de901a813b01440c18017010604b409c8133094e10bc21c80630e9201e4001901d012707348124003805a000a00bc12d002e03f4027c0470c2500fea9882d105a6412a00bc047000204b409c83a302ee05f40d88237007e0114252828f034a017426f80fd24f61874362824b0c5e039c027810d003e26cc37f8016809f04cc13783a302ee05f43a48291012a02b4049403f807e08dc000813304de04b409c83a302ee05f407e914d01ce0274027828f00ba49ec3a481230522028204ec3a311ee029c04a86f7019603147c6404f807e08dc000813304de04b409c83a302ee05f4303824b051e039c02e927b11ee1d2407980e502460a4404e81a70cbe250c896403f846e000409c83a302ee05f40d8803f0c0e069426f824b01ce04340278146821b20c413d80a281cf3f8c02dcfff039a4032027d219003e1c2400b403f825a013c08c4001825a2dd40098001252600fc027c047051e10c430e403f825a2dd406c8012800304cc0968b750246004c3a4807902920b340418139094e000481490f9208e00b406f803f085e131c89085a700a6039a01fc4a7008e44dc2b5824f0f461cfc087804f00a6403c890843102b500060968b750026016c2188871025a2dd4009805b085e009c099812d16ea048c009874900b610bc023803f0b5210c413781390d0e04f40a286cb0002043432f8584828b04b45ba82f100b6004c21780470266) (ReplayFast.packedGroup 6 0x3c0c78177005a028c0f3803b000200645b74001801a009423c802d002606c40208025001a00048d981b124724a040b4812f232e19fa020c76100b2001c0d6945f0aa611246c0403b82fa11e40d6800d004a00b400981b104ce098c9928185025215342a4861524721a4c0fb8280801f003401291b3005a37cc38993012a22084c0078015236e3edc01d83b729ce024201dc015233a079c03b4015aa224c048d981fb09a646743048076801f00340128df32a22084c1f6854907de00148e2882b236600b4009800f236e1ea40bb81b90122380a007c025001a0fb42a483ef000a46a40128013001a0fb40168df32a22084c2a493010362077408d812f2a7202447db400d812a00340128013018500360128015001e00040389197001a06640be81c9008e00b402080790dba460414e860927560d0c1a382cb04be0a02007c015001e0004038400f801e011c016803b074653cc0068025002646a408f809f02fa05dc03082610cbe07dc15a8019162a30ec32d400f805a011c01d94f3002a00340128001034601c407c807923521824007811f00861b3415a8d53008a196a021c047005a00ec01294f3002a000403891a9023e465c00981b11cd2131423e865b0b02541a01dc001004a0054006803b00f200b4141860901f201c400981770346010c45f91af0b4a12ec8d4800f0892156c34981f7003224a402b80f48087119c017804b015601bc65a813100862e1201dc025002a000403880f9001a00b4009803b012e068c03391af0b4a12ec8d4800f2741019e0008025001a00ec04b860102fa00b4009802f00c3030c055403b84c2009400a800100e2173401d85cd04c200540008071004a01841d180670c290186030826100023edc00a80251eae17340389197001a0e8c0bb86150daa079c1c5801e80c317341308025002a000403880f9001a00b4009808f074605f40d186150f1e49ec00791cd0976012c8db808d018605aa01dd3110c290056000800d0c16011c01681b1002a068c01d890d0dba02e43118621098100ee00a8047005a06c401d8573186e25c432d403b801a05f401280150c1600e41c986d5196e00940168047001a182c30880150346018423e803907261b540bb804d0c0a004c0d883bd1a0e0e6c09a812f098e166434994fd0032466ca73803a80c300e41c986d502ee05f402680130362130413e8557023e04bca8784f7235601841de839a80c32d7c52a8ccd015a404200ac025001a0e8c8d6809f0b361844305802d02fa05dc030829d2ade46b404f86050c2205fc96f8081162a006400a4081802a0064494816500ae3d42030c00d02fa00941d191ad25ce011c016801301010036023802d004a004c1d18061000201443af92e702fa0034040d4d1066204ea030c0010041011e1378103035a11e424d802d004a004c0d8804702d223443108599128a1a4a023c1ad08f2126c137802d004a004c0d88061008e0004365894501f213dc09487d7041501861378295025601c2023c26f020600b40d6847909361bac0128013036249fc8d480f9001e047c4c880bd243a011645884ba805b02540058025002600b4000817d0252030c02292e7008e06b4332847903ea234424f4047836252542db80250082013c0264045825e1b0c20682f900e246cc33f402d8002009400980c3005a0104022402d805a04ec0d8800b004a06b4332923908f2034499f8101232e05ec468867e808b00b40be8177027606c40b183a3008a00940098519008e16dc0278251009a18143af9261013e53440698061077204da030d3fb2a85013e2d88611020a0272023c6c30d8a01c4acb93050cfd00b60128013018604d40b0804102ee00b2020c025008e5444305860f00f100b6012832f0362058c1d18039005a1adc2d885b70416131c16591a9013a027c960402d804a04d40b08013065e030c19683070362058c02280630746002c0378041005a465c5aa8fbf00e1010665b898d00822a4c5868ad30a520202020cc6d1ac233d2016c0630dae00b4020838f03ae013c2ac808915ad013e13d81fb010a0eaa020c063197201040478559004e036c399873522921ce40308988804f029c01388b4808302240658a88805b263437f83bf0f361cdc06d80dd014e26cc047815d004f07f413d838a804b06c406c8285004a02541d1804702ee000409782b3031e0a3c01383ff005a16ec07b844502c61ad4920861325fe092c70181c109f605c406280c90daa007c0fe80a3038500b6012812f01b20a3c08b84df02fa063c00082b302ee011c04a8285008200540fb91e3056a02ec45a9189005a035c2dc804e81af036401092ff03810106142817d03c20102021c6ff0e122e1a020c001004a04bc04a817d01b2063c0bb80470082036401380d9022e137c05d823700ae010c06b802101be03d669f8b6e81af036411b85b9009e0052021c0d904210106012809501b20c1c11b83a304ea0e5464691490f2a2f441df402d81b2187430c85b907d5009606c8025000200b421e83ff00822ea42dc85bb02ee08dc023817d008607dc08b80bb09be013c04a80c300ae03d47ed81cb1dd5013e0fb8607050239cc4c9404381b200942dd823702fa0052020c0d902fa00942dd823723c60052016c0250b7203640c7800107ea4bfc002821902422ea44124025800205dc06c81b10116))) (q (ReplayFast.packedGroup 6 0x18441af81d50632007405d81c92aca015c04f836f1de1007605180cd00a5005600f800100060034ac086110c0a0d7c0be8177003a005405d803301da017c0ea8ef1046200ac13a823e806705dc001801f003a005405d800d0b620004ac086110c0a182c019803503aa559404a4035811a08840998139048204dc1c082ce806705f45c781d50272566498c813f20b9005600685b70b62002c0bb817d0006067400095810c221814305835f272e009c017825905b60054096813925ee0eb403d401583aa3b7cab2815d02be0052017d16322b600e40ea8edf03fe00bc0ae8015029e0102017c22125ae379a00ec17702fa007c0008003001a560430886050c160d7c65a802f004e00748b1915b03aa35440ba81931a790076001800106be003430586050c22560400f817702fa32d4017802703ee096416d859d236e16f476f85770ae6039c2a7812d026604e415884a1058e007408e402f8176051c6138ff304da025200fc00100060034ac086110c0a0d7c036805f03aa007c04f817d02ee480c1b680c7046200ae05181c90c221814305802713e228ac11f80190dfe0562013c96b014607a40c98c231385008e30280a5003206cc4fb401f800601b40068611000256040ea80cd01290036000835f001a007c91984070446027c011817d02ee009c015806f012900ae76f8cb502aa0642013d3352466009c7a386a51e7d009e69993350fda080489a900d1f6219b433480c114960bfc4d940238002007c46c9233055e298c141827100f1007e000805d00460034000835f02ee007c0be8139007e009c65a83bd035e03b48b1836306e2016c8db4027822a1ac488e401f803e008c0068001006e46cc1f8857f0a9e04b40998139009624ac15882c705e60a94635401f82ee008c036800d0002000c1af846703ee006405d802704c200bc1ee803712ea20ac8d983f10c2a05f42a4854b0afe044409c848b0442023c00f921914022d741368b34803f051c032801f2b2a36443a687b30d6200aa017c02702ee000c0fb80bb0032008c006837102fa04e458a803f03920ef402b89f6804f05dc013800d000606bc30481a900360a0c00c80230272539401f4027800600640d4817700460034000803723660fc42bf81330272009c304829b005d009e163901b20ba00cc0ab82a91685008e000809500460abc14182710105008e08a809500de3cda006c001001a008c36186c5266a01c48d9876102760be433f4023801a0004196802300e21fb42038405000a15240cf950680470c9c196832f001a000400583352366008c35d802707e215243df81f7036a541a013c6bb236600149219506804723648d983890afe0fc40bb8e09161624ac011821f1571008e58581db1e6d003609c86c5001a00dc9a640158ab20252006c003000248cc0bb817d22c21b0c1af80ed22c60dc400a800d0c1e0d8c01182db278a009c04a80af1659009e005801f003226cc37f80271825008e0b280ad01290036001800106be48cc0be8177002a458c1b880ed025a458436286c3035e18542bc800d0002002c19a837d02de08942d380c3071653bc00f89b301661bfc085822d143900568b1837101da458436286c30c0218242cf81af001a0794110808d00d600d401192da801b2e3c02494e8800700040018015010e04e400680eb06061b0a006c00302ee00548b18139010e000490582a10b6e04cc096800b02fa0abc006860d0742010c2ad806302a6408c35982d911ca099407986d5054e32dc1878c4e808718342db85b1013a139c027400d8006005409c80870002482c15085b70b6204cc006821b03a23f5c120931907020b3c09e837d0e29010637f8a16802b000c00a800102fa5604028817700520d7c03b91e7030a46cc12a866504ce456c27586410d721acc03182191c12209c018c5b70b6214dc005941b05ea0af443580fd04b5005600080310115000e000800302720054ac0803191b2008200ac003027201440458015035206940d691c4802b000c09c808b00a200040be82af238a018c00a400382fa000a012c59d2b3216f413d8ac08007018c02080252492000c00087ed080e101498e80050a9204ec1f98103092205ec4eb402580020abc0208177004a00c404540258002479c9238007000a08642cc859d0b2e0154704802f1a8602d4012900a808305dc00082af031a03ac02882a1025a04cc0a985990b7a15cc073880709420994048831b128d00c6099802904d100b637f88b4801b0034018800106be0e1a012c9b32b0a051a00ac135025e054c009c10d0ab9003e2ce8272801b003402884ad01150036000835f013e101a000c3a3001a0094007800103ee00540be83ef000a54448e2882b171e0a04026927b0c2900060068025001e37cc8e2800100260fb401689cf009500ee1ef8098801f0004021817d012a00ec071800e8077010c0c78177001a00948d9802d03621b344a2801902221cac8cd803b1aa602841a6834305d20a5409790de801f009402180a3031e11e4000800d005a004c0d881e70076010491c8169025e0392000c02d001e010c8db8000808706b40c78479001a00948d9802d002606c40f5804304ce098c0948549098648e405e91a90152027c1a48786808706c423c81ad03d6063c8d987610afe016492b80070f0e0d241a583cd016205341eb816c8003) (q (ReplayFast.packedGroup 6 0x3640008007088a1ffca524007800a001c19692cb0006036409c83e1064e16ec9309506800f000c00285bb001605f41d180d9000224e436191610afe062c00483e10fd6052413f81bb034a13a40068007278a090c45287e904f64aec1c6400da5764b6a003c0050006036449c857f0b7600243f5827f07c201b40c586c30c5e4584003817702fa0254000800d01763f5c15b802d136500361308007000600142dd800b02ee05f404a83a301b2000413d83750c2617346c4869b10d60eb412f80a701f6003454a86ff1511003605f8ae10ab203ba004c005000616ec49c86c307460004928842b0b4a10348c6813b0022126433f4007800e000c00285bb001605f404a83a301b2000465b8395001a003c8a4879516920024563400f812a05f4002800b196e3234003400d82fa0254002800b196e001c1b48c8d012a09d40038395000600142dd800b01b200048a48795169212e41df8c6d192e0c1c48293d30a6a24e42a9823880132414196800c800f05dc002800b16e100160bb800301b200140f8800716e2001c00180d9000a07c468380070006001406c81f107462bc40048007000a06a400180d9034a13e40f881f7002a02540be8c290a4607b41ce822e8013001c001800501b207c40be8cb6800f00140be8007001232d40be83a315ae0ddc00181a9041a07dc00a809502fa303c657866b08ee11c44408bb71902314c1c0828d063e065416140098e120e8c577836b002a001c2918003000a06a410681f7012a33cc613866b051603fc5ea875522920c1c39c87950fce50040748c6b070212e464a8d550519001e0bb80070e122dba003c17702fa2d5a002c17d02ee00145ab8007000a000c0be809507460364004855f001e32dc0e480290ab22edc0ef83730eaa1ce43b3877b223205441bc80e90f7a099c629862f1889003e0be8cb8801305f41d1800515ad001e002817d1969001604a8191039209d41d18d2f02ee003c0048007000a0c1c1df8795229232345b7400787460552002c00500da025413a800f02ee2dbc05680ef1a11001600b800302fa02540c881c904ea003c06c823509ce05dc1d18001011616e42d98005014646dc00c81290026007c00380bb0341006600183a30392028c06c843d01163e3409d860d1ab2084a004c395171100160c88003002e0364045843d000a16cc08785b9001e07240bb80950746028c1fa915b0432317404d810905f2181c00c83950011006618a8b42801300540c881c9001e000c1d191b70146036472787550e7225fc42887b6800b000c2dc81c9033205dc0be80950746036400080a307ea0024002915b04323174093860d05020eb4109807d0171005e0c880190006036411a800100d2005c92482170cfd005e00180d9032208d427381c902fa02541d180010036008442493a90b723674266810f00220014ab68c5d0276183414081070282005a00dc00301b2064411a806902fa005404a81c904ea003c27383a31a5e00a40bb800100da01cc03a8133025a10c40a587ff0c360c04140898d014646dc00d80a71062208442d401b81aa1ccc39b91490f363a1ca7283be803307240cc800301b252ec6ef829d021e4b54424400f800606440e480190e06036411a84e702ee0e8c000800f22b6487c0ae801b24d2007418d85b9000e156c7cc81390fee061c0fc401b8392000c0bb915b0746487c06c85b3146a039412381391332048c3528fb0801f000c0c881c900321c0c06c823509ce00a40be83a300360074051815d1062039409c8135025e0084045800f04ba10041f4401d800606440e480190e06036411a84e700024f54764801d0afe001c32283f4803b000c06c80011d924f540e483a3042654ac051815d03f2039200dc003012a06440e482750032036411a84e7033200042dc85b3000e156c00d831b003a1a549328173075a084c1a385ff0c1a096a00ec00301b208d427385b90b66001c0878015012a05f4000801d02720cc409783ad052e0c14928815301922ae200fc55b030e48141a28592803b000c00a809501b2007c17990fd0862007200fc003012a0364000812d099a0844303801d10a244ba00ec6a71e520324878401b833200540008ff30c1a181c109918124ca0d0c1a3825f24a203840978955202500663818177012a05f40f98aff01760a047f9401580020172007c00301b20084000803d01be01fa006c2051271001e0e980168007000c000800d0c16024c00c8003001a00548f38007238a05dc00280b70c22182ca8791b325de08840048dd5030a15d4000958106be0074482800f02fa006c09384af064e550c17c8030803704ec35b811c801f1844302817d001e006c5be8b8e803b0454078401b895e2e3c1d680ce8033000c006801523ce001c0bb8005016e18448d9860b25de08846ea80012b020064138814e803304544148fee802b008c0bb801902fa0004001800d2b021844302860b06be067400d801503aa007c00e802703920b6c066802e802b008c001800d003205f400a869d00025604308860b06be03b409c812d0412053c110808d004a38b4120402380320004001800d2b02184406182088033005434e800100060034308860b06be008c0be8018804706640e4829d014652ec01540198d3a181405580a500322494011402b844200ea00fc0150d3a0004001800d2b02) (ReplayFast.packedGroup 0 0x180050b76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36564 : (runProg 6 (evenMask 217) (s36564,get4 s36564 0) p36564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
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
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h20 h38 h39 h44 h64 h72 h76 h80 h102 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36564 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7122,(R u1 Z6 1)⟩,⟨Z1114,(R Z4781 u72 72),Z1114,Z1114⟩,⟨Z1801,(R (R Z5523 u38 38) u102 102),Z1801,Z1801⟩,⟨(R u120 Z2869 120),Z6402,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z218,Z4187,(R (R Z7546 u44 44) u108 108),Z218⟩,⟨(R (R Z1248 u72 72) u84 84),Z5058,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2133,(R (R Z5654 u38 38) u102 102),Z2133,Z2133⟩,⟨Z3035,Z6570,Z3035,Z3035⟩⟩,⟨⟨(R u76 Z500 76),Z4415,Z7733,(R u76 Z500 76)⟩,⟨Z1410,Z5182,Z1410,Z1410⟩,⟨(R u45 Z2335 45),(R (R Z5808 u38 38) u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3270 64),Z6800,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4593 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z5305,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),(R (R Z6074 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3574,(R (R Z6964 u44 44) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3982 u72 72),(R (R Z7258 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1144,(R (R (R Z4817 u38 38) u72 72) u102 102),Z1144,Z1144⟩,⟨Z1834,(R (R Z5552 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u113 Z2921 113),Z6436,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4219 u38 38) u102 102),(R (R Z7581 u44 44) u108 108),(R (R Z296 u72 72) u102 102)⟩,⟨Z1316,Z5099,Z1316,Z1316⟩,⟨(R Z2186 u108 108),Z5700,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3054,Z6622,Z3054,Z3054⟩⟩,⟨⟨(R u76 Z548 76),Z4460,(R (R Z7778 u44 44) u108 108),(R u76 Z548 76)⟩,⟨Z1443,Z5219,Z1443,Z1443⟩,⟨(R u45 Z2394 45),Z5861,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,Z6826,Z3335,Z3335⟩⟩,⟨⟨Z934,(R (R Z4620 u38 38) u102 102),Z934,Z934⟩,⟨(R u29 Z1568 29),Z5432,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2613 113),Z6128,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3620,Z6995,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4022 u72 72),(R (R Z7370 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z1173,(R (R (R Z4840 u38 38) u72 72) u102 102),Z1173,Z1173⟩,⟨(R Z1868 u108 108),Z5580,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2975,Z6480,Z2975,Z2975⟩⟩,⟨⟨Z354,Z4316,Z7620,Z354⟩,⟨Z1354,Z5121,Z1354,Z1354⟩,⟨(R Z2236 u108 108),Z5738,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3102 u108 108),Z6662,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4510,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),Z5242,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2492 49),Z5980,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3424,(R (R Z6864 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u20 Z992 20),Z4700,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u80 Z1638 80),Z5462,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2708 113),Z6202,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3708,Z7025,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,Z7507,(R u65 Z126 65)⟩,⟨Z1201,(R (R (R Z4869 u38 38) u72 72) u102 102),Z1201,Z1201⟩,⟨(R u39 Z2001 39),Z5615,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2996,Z6528,Z2996,Z2996⟩⟩,⟨⟨(R u65 Z440 65),Z4367,(R (R Z7670 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1386,Z5147,Z1386,Z1386⟩,⟨(R u109 Z2316 109),Z5773,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3207 u128 128),Z6725,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4546,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1499 93),Z5267,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),Z6020,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,(R (R Z6910 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4754 u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1734 u38 38),Z5494,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2775 120),Z6352,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3762,Z7099,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R Z7138 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1119,(R Z4800 u72 72),Z1119,Z1119⟩,⟨(R Z1814 u103 103),Z5529,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2876 120),Z6412,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4198,Z7552,(R u65 Z232 65)⟩,⟨(R u29 Z1266 29),Z5062,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2157 u44 44),Z5662,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3042,Z6579,Z3042,Z3042⟩⟩,⟨⟨Z512,Z4422,Z7743,Z512⟩,⟨Z1414,Z5190,Z1414,Z1414⟩,⟨(R u109 Z2358 109),(R (R Z5815 u38 38) u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3277 64),Z6807,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4599 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5312,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2576 49),Z6082,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,Z6973,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3995 u72 72),(R (R Z7274 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1148,(R Z4823 u72 72),Z1148,Z1148⟩,⟨Z1847,(R (R Z5557 u38 38) u102 102),Z1847,Z1847⟩,⟨(R u113 Z2934 113),Z6452,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u39 Z304 39),Z4232,Z7586,(R u39 Z304 39)⟩,⟨Z1327,Z5103,Z1327,Z1327⟩,⟨Z2209,Z5707,Z2209,Z2209⟩,⟨Z3061,(R (R Z6634 u44 44) u108 108),Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4467,(R (R Z7798 u44 44) u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u76 Z1451 76),Z5224,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2398 45),Z5868,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3352,(R (R Z6832 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z953,Z4663,Z953,Z953⟩,⟨(R u93 Z1582 93),Z5441,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2617 113),(R (R Z6142 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3639,Z7004,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4030 u72 72),(R (R Z7380 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z1181,(R Z4847 u72 72),Z1181,Z1181⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5589 u38 38) u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2983,Z6498,Z2983,Z2983⟩⟩,⟨⟨Z360,Z4332,Z7637,Z360⟩,⟨Z1358,Z5126,Z1358,Z1358⟩,⟨(R Z2240 u108 108),Z5745,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6690,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4520 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5247,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),Z5992,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,Z6869,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z996 20),Z4706,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u80 Z1649 80),Z5468,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2720 113),Z6212,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3718,Z7060,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,Z7513,(R u65 Z130 65)⟩,⟨(R u20 Z1206 20),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z2035 39),(R (R Z5620 u38 38) u102 102),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3005,Z6538,Z3005,Z3005⟩⟩,⟨⟨Z459,Z4375,(R (R Z7690 u44 44) u108 108),Z459⟩,⟨Z1393,(R (R Z5158 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u109 Z2320 109),Z5786,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3216 64),Z6735,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4552,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),(R (R Z5278 u38 38) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),Z6046,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,Z6946,Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4765 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z5500,Z1753,Z1753⟩,⟨(R u39 Z2803 39),Z6362,(R u39 Z2803 39),(R u39 Z2803 39)⟩,⟨Z3767,Z7103,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R (R Z7155 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1127,(R Z4806 u72 72),Z1127,Z1127⟩,⟨Z1819,Z5535,Z1819,Z1819⟩,⟨(R u120 Z2885 120),Z6418,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z255,Z4203,Z7568,Z255⟩,⟨(R u93 Z1286 93),Z5070,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R (R Z5674 u38 38) u102 102),Z2171,Z2171⟩,⟨Z3046,Z6590,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4434 u38 38) u102 102),(R (R Z7751 u44 44) u108 108),(R u76 Z539 76)⟩,⟨Z1420,Z5209,Z1420,Z1420⟩,⟨(R u109 Z2365 109),Z5845,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3319,Z6813,Z3319,Z3319⟩⟩,⟨⟨Z908,(R (R Z4610 u38 38) u102 102),Z908,Z908⟩,⟨(R u29 Z1554 29),(R (R Z5422 u38 38) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2588 49),Z6114,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3596,Z6978,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4002 u72 72),Z7328,(R u65 Z62 65)⟩,⟨Z1158,(R Z4827 u72 72),Z1158,Z1158⟩,⟨Z1854,Z5570,Z1854,Z1854⟩,⟨Z2947,Z6462,Z2947,Z2947⟩⟩,⟨⟨(R u39 Z315 39),Z4244,(R (R Z7598 u44 44) u108 108),(R u39 Z315 39)⟩,⟨Z1335,Z5109,Z1335,Z1335⟩,⟨(R Z2214 u44 44),(R (R Z5719 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u64 Z3070 64),(R (R Z6642 u44 44) u108 108),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u76 Z599 76),Z4486,(R (R Z7818 u44 44) u108 108),(R u76 Z599 76)⟩,⟨(R Z1461 u84 84),Z5229,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2420 109),Z5954,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3375,(R (R Z6841 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z982,Z4670,Z982,Z982⟩,⟨(R u93 Z1592 93),Z5449,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 Z2659 120),Z6148,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3649,(R (R Z7016 u44 44) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4040 u72 72),(R (R Z7494 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z1191,(R Z4854 u72 72),Z1191,Z1191⟩,⟨(R u39 Z1984 39),Z5598,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2987,(R (R Z6506 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨Z369,Z4342,(R (R Z7645 u44 44) u108 108),Z369⟩,⟨Z1368,Z5135,Z1368,Z1368⟩,⟨(R u45 Z2303 45),Z5752,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6714,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),Z4531,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),Z5255,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),(R (R Z6002 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,Z6889,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z1000 20),Z4724,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5475 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2755 u38 38) u56 56),Z6258,(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩,⟨Z3733,Z7082,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4154 u38 38) u102 102),Z7519,(R Z163 u12 12)⟩,⟨(R u20 Z1213 20),(R Z4887 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5633,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z3026,(R (R Z6544 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨Z478,(R (R Z4386 u38 38) u102 102),(R (R Z7705 u44 44) u108 108),Z478⟩,⟨Z1401,(R (R Z5163 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u109 Z2324 109),(R (R Z5797 u38 38) u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3258 u128 128),(R (R Z6741 u44 44) u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4556 u38 38) u102 102),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1507 29),(R (R Z5283 u38 38) u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),Z6054,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3539,(R (R Z6952 u44 44) u108 108),Z3539,Z3539⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4770 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1761 u102 102),Z5507,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 Z2817 120),(R (R Z6374 u44 44) u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3794,Z7110,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R (R Z7220 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1135,(R Z4812 u72 72),Z1135,Z1135⟩,⟨Z1825,Z5540,Z1825,Z1825⟩,⟨(R (R u120 Z2890 120) u128 128),Z6428,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z281,Z4210,Z7573,Z281⟩,⟨Z1304,Z5091,Z1304,Z1304⟩,⟨Z2182,(R (R Z5679 u38 38) u102 102),Z2182,Z2182⟩,⟨Z3050,(R (R Z6604 u44 44) u108 108),Z3050,Z3050⟩⟩,⟨⟨(R u76 Z544 76),Z4447,Z7770,(R u76 Z544 76)⟩,⟨(R u20 Z1428 20),(R (R Z5213 u38 38) u102 102),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5854,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3326,Z6820,Z3326,Z3326⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4615 u38 38) u102 102),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1564 29),Z5428,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),Z6120,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3616,(R (R Z6985 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4012 u72 72),Z7341,(R u65 Z66 65)⟩,⟨Z1169,(R Z4835 u72 72),Z1169,Z1169⟩,⟨Z1863,Z5575,Z1863,Z1863⟩,⟨Z2962,Z6472,Z2962,Z2962⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4250,(R (R Z7612 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1347,Z5114,Z1347,Z1347⟩,⟨Z2231,(R (R Z5724 u38 38) u102 102),Z2231,Z2231⟩,⟨Z3093,Z6654,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4496,(R (R Z7824 u44 44) u108 108),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1473 29),Z5234,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5964,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3397,(R (R Z6856 u44 44) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R Z986 u84 84),Z4687,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1604,Z5457,Z1604,Z1604⟩,⟨(R u120 Z2666 120),Z6160,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3684,(R (R Z7020 u44 44) u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4046 u72 72),Z7501,(R u65 Z116 65)⟩,⟨Z1197,(R (R (R Z4859 u38 38) u72 72) u102 102),Z1197,Z1197⟩,⟨(R u39 Z1996 39),Z5605,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2991,Z6514,Z2991,Z2991⟩⟩,⟨⟨(R Z377 u16 16),Z4360,(R (R Z7660 u44 44) u108 108),(R Z377 u16 16)⟩,⟨Z1380,Z5141,Z1380,Z1380⟩,⟨(R u45 Z2312 45),(R (R Z5758 u38 38) u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,Z6720,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z708 80),Z4535,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1495 93),Z5261,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),Z6010,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,Z6895,Z3464,Z3464⟩⟩,⟨⟨(R u20 Z1004 20),Z4731,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5480 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2764 120),(R (R Z6268 u44 44) u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3756,Z7089,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,Z4172,Z7533,Z194⟩,⟨Z1229,(R Z4897 u72 72),Z1229,Z1229⟩,⟨(R u109 Z2110 109),Z5646,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3031,Z6554,Z3031,Z3031⟩⟩,⟨⟨(R u76 Z496 76),Z4402,(R (R Z7714 u44 44) u108 108),(R u76 Z496 76)⟩,⟨Z1406,Z5176,Z1406,Z1406⟩,⟨Z2329,(R (R Z5802 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3263,Z6793,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4583,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1527 93),Z5298,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),Z6062,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3553,Z6959,Z3553,Z3553⟩⟩,⟨⟨Z1096,(R Z4774 u72 72),Z1096,Z1096⟩,⟨(R u39 Z1770 39),Z5518,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2828,Z6384,Z2828,Z2828⟩,⟨Z3813,Z7118,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3848,Z7123,(R u1 Z18 1)⟩,⟨Z1116,(R Z4782 u72 72),Z1116,Z1116⟩,⟨Z1811,Z5525,Z1811,Z1811⟩,⟨(R u120 Z2870 120),Z6404,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4188,(R (R Z7547 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1254,Z5059,Z1254,Z1254⟩,⟨Z2145,Z5658,Z2145,Z2145⟩,⟨Z3037,(R (R Z6574 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z501 76),Z4416,(R (R Z7734 u44 44) u108 108),(R u76 Z501 76)⟩,⟨Z1411,Z5184,Z1411,Z1411⟩,⟨(R u45 Z2336 45),(R (R Z5809 u38 38) u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3271 64),Z6801,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4594 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),Z5306,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2558 113),(R (R Z6076 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,Z6965,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,(R Z3984 u72 72),(R (R Z7265 u44 44) u108 108),Z35⟩,⟨Z1145,(R Z4819 u72 72),Z1145,Z1145⟩,⟨Z1837,(R (R Z5553 u38 38) u102 102),Z1837,Z1837⟩,⟨(R u113 Z2927 113),Z6440,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4220 u38 38) u102 102),Z7582,(R (R Z297 u72 72) u102 102)⟩,⟨Z1321,Z5100,Z1321,Z1321⟩,⟨Z2187,Z5701,Z2187,Z2187⟩,⟨Z3056,(R (R Z6630 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨Z554,Z4462,(R (R Z7779 u44 44) u108 108),Z554⟩,⟨(R u76 Z1445 76),Z5220,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2395 45),Z5862,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3337,Z6829,Z3337,Z3337⟩⟩,⟨⟨Z936,Z4651,Z936,Z936⟩,⟨(R u29 Z1569 29),(R (R Z5434 u38 38) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2614 113),Z6132,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3632,Z6997,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4026 u72 72),(R (R Z7377 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1175,(R Z4842 u72 72),Z1175,Z1175⟩,⟨(R Z1869 u108 108),Z5584,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2976,Z6484,Z2976,Z2976⟩⟩,⟨⟨Z356,Z4318,Z7630,Z356⟩,⟨Z1355,Z5122,Z1355,Z1355⟩,⟨(R Z2237 u108 108),Z5740,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6664,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4516,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1484 93),Z5244,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2494 49),Z5984,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3427,(R (R Z6865 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u20 Z993 20),Z4702,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u80 Z1640 80),Z5463,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2713 113),(R (R Z6206 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3710,Z7055,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,Z7508,(R u65 Z127 65)⟩,⟨(R u20 Z1202 20),(R (R (R Z4870 u38 38) u72 72) u102 102),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z2002 39),Z5616,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2997,Z6534,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z441 65),Z4368,(R (R Z7671 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z5148 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u109 Z2317 109),Z5780,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3208 u128 128),Z6727,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4547,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,(R (R Z5268 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2519 113),Z6030,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3505,Z6911,Z3505,Z3505⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4756 u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1735 u38 38),Z5496,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2778,Z6354,Z2778,Z2778⟩,⟨Z3763,(R (R Z7100 u44 44) u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R (R Z7145 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z1121,(R Z4801 u72 72),Z1121,Z1121⟩,⟨Z1815,Z5530,Z1815,Z1815⟩,⟨(R u120 Z2878 120),Z6414,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4199,Z7554,(R u65 Z233 65)⟩,⟨(R u29 Z1267 29),(R (R Z5064 u38 38) u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2158 u44 44),(R (R Z5663 u38 38) u102 102),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3043,Z6580,Z3043,Z3043⟩⟩,⟨⟨Z531,Z4423,(R (R Z7748 u44 44) u108 108),Z531⟩,⟨(R u20 Z1415 20),Z5191,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2359 109),(R (R Z5816 u38 38) u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3280 64),Z6810,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4602 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),Z5418,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2578 49),Z6086,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3593,Z6974,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3996 u72 72),(R (R Z7313 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z1149,(R Z4824 u72 72),Z1149,Z1149⟩,⟨Z1848,(R (R Z5558 u38 38) u102 102),Z1848,Z1848⟩,⟨(R u113 Z2939 113),Z6456,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z308,Z4234,(R (R Z7590 u44 44) u108 108),Z308⟩,⟨Z1328,Z5104,Z1328,Z1328⟩,⟨(R Z2210 u44 44),(R (R Z5708 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 Z3063 64),(R (R Z6636 u44 44) u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4470,(R (R Z7799 u44 44) u108 108),(R u76 Z593 76)⟩,⟨Z1452,Z5225,Z1452,Z1452⟩,⟨(R u109 Z2409 109),Z5872,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3353,Z6833,Z3353,Z3353⟩⟩,⟨⟨Z962,Z4666,Z962,Z962⟩,⟨(R u93 Z1583 93),Z5442,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2628,(R (R Z6143 u44 44) u108 108),Z2628,Z2628⟩,⟨Z3642,(R (R Z7009 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4032 u72 72),(R (R Z7381 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1184,(R Z4848 u72 72),Z1184,Z1184⟩,⟨(R u39 Z1978 39),Z5593,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2984,Z6499,Z2984,Z2984⟩⟩,⟨⟨Z363,(R (R Z4334 u38 38) u102 102),Z7638,Z363⟩,⟨Z1359,(R (R Z5129 u38 38) u102 102),Z1359,Z1359⟩,⟨Z2241,Z5746,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6692,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4526,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5249 u38 38) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),Z5994,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,Z6871,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z997 20),Z4708,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1654 u128 128),Z5471,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2731,Z6218,Z2731,Z2731⟩,⟨Z3719,(R (R Z7061 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,Z4142,(R (R Z7515 u44 44) u108 108),Z139⟩,⟨(R u20 Z1207 20),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u39 Z2037 39),(R (R Z5622 u38 38) u102 102),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3006,Z6540,Z3006,Z3006⟩⟩,⟨⟨Z465,Z4378,Z7691,Z465⟩,⟨Z1394,(R (R Z5159 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u109 Z2321 109),Z5787,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,Z6736,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4553 u38 38) u102 102),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1504 29),(R (R Z5279 u38 38) u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2528 49),Z6048,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3533,Z6947,Z3533,Z3533⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4766 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1754,Z5501,Z1754,Z1754⟩,⟨(R u39 Z2806 39),Z6366,(R u39 Z2806 39),(R u39 Z2806 39)⟩,⟨Z3773,Z7105,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R (R Z7156 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z1131,(R Z4808 u72 72),Z1131,Z1131⟩,⟨Z1821,Z5536,Z1821,Z1821⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z6422 u44 44) u108 108),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z261,Z4206,Z7570,Z261⟩,⟨(R u93 Z1287 93),Z5071,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,(R (R Z5675 u38 38) u102 102),Z2179,Z2179⟩,⟨Z3047,Z6592,Z3047,Z3047⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4435 u38 38) u102 102),(R (R Z7752 u44 44) u108 108),(R u76 Z541 76)⟩,⟨(R u20 Z1422 20),Z5210,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R Z2381 u102 102),Z5846,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3320,Z6815,Z3320,Z3320⟩⟩,⟨⟨Z926,(R (R Z4611 u38 38) u102 102),Z926,Z926⟩,⟨(R u29 Z1555 29),Z5424,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2589 49),Z6116,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3613,Z6979,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4003 u72 72),Z7332,(R u65 Z63 65)⟩,⟨Z1160,(R (R (R Z4829 u38 38) u72 72) u102 102),Z1160,Z1160⟩,⟨Z1856,Z5571,Z1856,Z1856⟩,⟨Z2952,(R (R Z6466 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R u39 Z320 39),Z4246,Z7599,(R u39 Z320 39)⟩,⟨Z1337,Z5110,Z1337,Z1337⟩,⟨Z2215,(R (R Z5720 u38 38) u102 102),Z2215,Z2215⟩,⟨Z3080,(R (R Z6644 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4487,(R (R Z7820 u44 44) u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1469 29),Z5230,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2421 109),Z5956,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3392,Z6843,Z3392,Z3392⟩⟩,⟨⟨(R Z983 u84 84),Z4671,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1593 93),Z5451,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u120 Z2660 120),Z6150,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3656,(R (R Z7017 u44 44) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4042 u72 72),Z7495,(R u1 Z103 1)⟩,⟨Z1193,(R Z4856 u72 72),Z1193,Z1193⟩,⟨(R u39 Z1987 39),(R (R Z5599 u38 38) u102 102),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2988,(R (R Z6508 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨Z372,Z4350,Z7647,Z372⟩,⟨Z1369,Z5136,Z1369,Z1369⟩,⟨(R u45 Z2304 45),(R (R Z5754 u38 38) u102 102),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3158,Z6717,Z3158,Z3158⟩⟩,⟨⟨(R Z694 u16 16),Z4532,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1492 93),Z5256,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),(R (R Z6004 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,Z6890,Z3460,Z3460⟩⟩,⟨⟨(R u20 Z1001 20),Z4726,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5476 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2756 u56 56),Z6260,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3735,Z7083,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4155 u38 38) u102 102),Z7520,(R u76 Z176 76)⟩,⟨Z1215,(R Z4888 u72 72),Z1215,Z1215⟩,⟨(R u120 Z2073 120),Z5638,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3028,Z6546,Z3028,Z3028⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4388 u38 38) u102 102),Z7706,(R Z483 u12 12)⟩,⟨Z1402,(R (R Z5164 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u109 Z2325 109),(R (R Z5799 u38 38) u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3259 u128 128),Z6742,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z807 80),Z4568,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1508 29),(R (R Z5284 u38 38) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2550 113),Z6056,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3540,Z6953,Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4771 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1762,Z5508,Z1762,Z1762⟩,⟨(R u120 Z2818 120),Z6378,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3795,(R (R Z7111 u44 44) u108 108),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,(R (R Z7231 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1140,(R Z4814 u72 72),Z1140,Z1140⟩,⟨Z1828,Z5541,Z1828,Z1828⟩,⟨(R (R u120 Z2891 120) u128 128),Z6430,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z290,Z4211,Z7575,Z290⟩,⟨Z1307,(R (R Z5093 u38 38) u102 102),Z1307,Z1307⟩,⟨(R Z2183 u108 108),Z5688,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3051,Z6606,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z545 76),Z4450,Z7771,(R u76 Z545 76)⟩,⟨(R u20 Z1431 20),Z5215,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u45 Z2385 45),Z5855,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3327,Z6821,Z3327,Z3327⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4616 u38 38) u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1565 29),Z5429,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2604 113),Z6122,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3617,Z6986,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4014 u38 38) u72 72) u102 102),(R (R Z7346 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z1170,(R Z4836 u72 72),Z1170,Z1170⟩,⟨(R Z1865 u108 108),Z5576,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2965,Z6474,Z2965,Z2965⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4251,(R (R Z7614 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1348,Z5115,Z1348,Z1348⟩,⟨Z2232,Z5733,Z2232,Z2232⟩,⟨(R (R Z3099 u108 108) u128 128),Z6656,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4502,(R (R Z7825 u44 44) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1474 29),Z5236,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u80 Z2470 80),Z5974,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3399,Z6857,Z3399,Z3399⟩⟩,⟨⟨Z988,Z4690,Z988,Z988⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u120 Z2671 120),Z6184,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3688,Z7022,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4047 u72 72),Z7503,(R u65 Z117 65)⟩,⟨Z1198,(R Z4863 u72 72),Z1198,Z1198⟩,⟨(R u39 Z1998 39),Z5606,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2993,Z6516,Z2993,Z2993⟩⟩,⟨⟨(R Z378 u16 16),Z4362,(R (R Z7667 u44 44) u108 108),(R Z378 u16 16)⟩,⟨Z1381,Z5143,Z1381,Z1381⟩,⟨(R u109 Z2313 109),(R (R Z5759 u38 38) u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,Z6722,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z712 80),Z4536,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1496 93),Z5263,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),Z6012,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,Z6903,Z3465,Z3465⟩⟩,⟨⟨(R u20 Z1005 20),Z4732,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5489,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2769,Z6270,Z2769,Z2769⟩,⟨Z3758,Z7095,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4178,Z7534,(R u1 Z195 1)⟩,⟨(R u120 Z1231 120),(R Z4901 u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z2115 109),Z5650,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3032,Z6556,Z3032,Z3032⟩⟩,⟨⟨(R u76 Z497 76),Z4404,(R (R Z7715 u44 44) u108 108),(R u76 Z497 76)⟩,⟨Z1407,Z5177,Z1407,Z1407⟩,⟨(R u45 Z2330 45),(R (R Z5804 u38 38) u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3265 64),Z6794,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4584,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1528 93),Z5300,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2554 113),Z6066,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3564,Z6960,Z3564,Z3564⟩⟩,⟨⟨Z1107,(R (R (R Z4775 u38 38) u72 72) u102 102),Z1107,Z1107⟩,⟨Z1789,Z5519,Z1789,Z1789⟩,⟨Z2831,Z6386,Z2831,Z2831⟩,⟨Z3816,Z7119,Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,Z7126,(R u65 Z19 65)⟩,⟨Z1117,(R Z4783 u72 72),Z1117,Z1117⟩,⟨(R Z1812 u103 103),Z5526,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2872 120),Z6406,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4194,(R (R Z7549 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z5060,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2154,Z5660,Z2154,Z2154⟩,⟨Z3038,(R (R Z6576 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨Z504,Z4418,(R (R Z7741 u44 44) u108 108),Z504⟩,⟨Z1412,Z5185,Z1412,Z1412⟩,⟨(R u45 Z2339 45),(R (R Z5810 u38 38) u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3274 64),Z6803,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4595 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),Z5310,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2574,Z6078,Z2574,Z2574⟩,⟨Z3578,Z6969,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3990 u72 72),(R (R Z7272 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1146,(R Z4820 u72 72),Z1146,Z1146⟩,⟨(R Z1844 u44 44),(R (R Z5554 u38 38) u102 102),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2928 113),Z6444,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4227,Z7583,(R (R Z299 u72 72) u102 102)⟩,⟨Z1322,Z5101,Z1322,Z1322⟩,⟨(R Z2188 u108 108),Z5705,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 Z3057 64),(R (R Z6631 u44 44) u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z557,Z4463,(R (R Z7780 u44 44) u108 108),Z557⟩,⟨Z1446,Z5221,Z1446,Z1446⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5866,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3339,Z6830,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z941 20),Z4654,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1580 93),Z5438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2615 113),Z6136,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3633,(R (R Z7002 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,(R Z4027 u72 72),(R (R Z7378 u44 44) u108 108),Z87⟩,⟨Z1179,(R Z4844 u72 72),Z1179,Z1179⟩,⟨(R Z1870 u108 108),Z5585,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2978,Z6488,Z2978,Z2978⟩⟩,⟨⟨Z357,Z4322,Z7635,Z357⟩,⟨Z1356,Z5124,Z1356,Z1356⟩,⟨(R Z2238 u108 108),Z5742,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6668,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4518 u38 38) u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z5245,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2498 49),Z5986,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3428,(R (R Z6866 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u20 Z994 20),Z4703,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u80 Z1644 80),(R (R Z5464 u38 38) u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2714 113),(R (R Z6208 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3715,Z7056,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,Z7509,(R u65 Z128 65)⟩,⟨Z1203,(R (R (R Z4871 u38 38) u72 72) u102 102),Z1203,Z1203⟩,⟨(R u39 Z2003 39),(R (R Z5618 u38 38) u102 102),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2998,Z6535,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z446 65),Z4370,Z7675,(R u65 Z446 65)⟩,⟨Z1390,Z5152,Z1390,Z1390⟩,⟨(R u109 Z2318 109),Z5781,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z6729,Z3209,Z3209⟩⟩,⟨⟨(R Z747 u16 16),Z4550,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),Z5272,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),Z6032,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3527,Z6924,Z3527,Z3527⟩⟩,⟨⟨Z1042,(R Z4757 u72 72),Z1042,Z1042⟩,⟨Z1736,Z5497,Z1736,Z1736⟩,⟨(R Z2785 u102 102),Z6356,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3764,Z7101,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R (R Z7152 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z1122,(R Z4802 u72 72),Z1122,Z1122⟩,⟨(R Z1817 u103 103),Z5531,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2879 120),Z6415,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z244,Z4200,Z7564,Z244⟩,⟨Z1278,Z5067,Z1278,Z1278⟩,⟨(R Z2159 u44 44),Z5667,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3044,Z6584,Z3044,Z3044⟩⟩,⟨⟨(R Z533 u12 12),Z4426,(R (R Z7749 u44 44) u108 108),(R Z533 u12 12)⟩,⟨Z1417,Z5192,Z1417,Z1417⟩,⟨(R u109 Z2361 109),Z5840,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3283 64),(R (R Z6811 u44 44) u108 108),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z883,(R (R Z4603 u38 38) u102 102),Z883,Z883⟩,⟨Z1552,Z5419,Z1552,Z1552⟩,⟨(R u49 Z2579 49),Z6096,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3594,(R (R Z6975 u44 44) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u72 72),Z7320,(R u1 Z44 1)⟩,⟨Z1154,(R Z4825 u72 72),Z1154,Z1154⟩,⟨Z1850,Z5567,Z1850,Z1850⟩,⟨Z2942,Z6458,Z2942,Z2942⟩⟩,⟨⟨(R u39 Z309 39),Z4236,Z7591,(R u39 Z309 39)⟩,⟨Z1329,(R (R Z5106 u38 38) u102 102),Z1329,Z1329⟩,⟨(R Z2211 u44 44),Z5712,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 Z3065 64),(R (R Z6638 u44 44) u108 108),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4471,(R (R Z7800 u44 44) u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u76 Z1455 76),(R (R Z5226 u38 38) u102 102),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2411 109),Z5919,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3361,Z6834,Z3361,Z3361⟩⟩,⟨⟨Z979,Z4667,Z979,Z979⟩,⟨(R u93 Z1590 93),Z5443,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u20 Z2648 20),(R (R Z6144 u44 44) u108 108),(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3644,Z7012,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4038 u72 72),Z7489,(R u1 Z92 1)⟩,⟨Z1186,(R (R (R Z4850 u38 38) u72 72) u102 102),Z1186,Z1186⟩,⟨(R u39 Z1980 39),Z5595,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2985,Z6500,Z2985,Z2985⟩⟩,⟨⟨Z365,(R (R Z4335 u38 38) u102 102),Z7640,Z365⟩,⟨Z1360,Z5132,Z1360,Z1360⟩,⟨(R u45 Z2298 45),Z5750,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6704,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z671,Z4527,Z671,Z671⟩,⟨(R u93 Z1489 93),Z5252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z5996,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3455,Z6887,Z3455,Z3455⟩⟩,⟨⟨(R u20 Z998 20),Z4722,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5472,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2734,Z6244,Z2734,Z2734⟩,⟨Z3722,Z7064,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,Z4146,Z7516,Z141⟩,⟨Z1209,(R Z4884 u72 72),Z1209,Z1209⟩,⟨(R u39 Z2039 39),(R (R Z5623 u38 38) u102 102),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3009,(R (R Z6542 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨Z466,Z4379,(R (R Z7698 u44 44) u108 108),Z466⟩,⟨Z1395,(R (R Z5160 u38 38) u102 102),Z1395,Z1395⟩,⟨(R u109 Z2322 109),Z5788,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3254,Z6737,Z3254,Z3254⟩⟩,⟨⟨Z776,(R (R Z4554 u38 38) u102 102),Z776,Z776⟩,⟨(R u29 Z1505 29),(R (R Z5280 u38 38) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),Z6050,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3536,Z6948,Z3536,Z3536⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4767 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1759 u102 102),Z5502,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u39 Z2807 39),Z6367,(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3774,Z7107,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R (R Z7208 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z1133,(R Z4810 u72 72),Z1133,Z1133⟩,⟨Z1822,Z5537,Z1822,Z1822⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z6424 u44 44) u108 108),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z270 u38 38),Z4207,(R (R Z7571 u44 44) u108 108),(R Z270 u38 38)⟩,⟨(R u93 Z1292 93),Z5072,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,(R (R Z5677 u38 38) u102 102),Z2180,Z2180⟩,⟨Z3048,Z6596,Z3048,Z3048⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4436 u38 38) u102 102),Z7754,(R u76 Z542 76)⟩,⟨(R u20 Z1424 20),Z5211,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2382,Z5851,Z2382,Z2382⟩,⟨Z3323,Z6818,Z3323,Z3323⟩⟩,⟨⟨Z927,(R (R Z4612 u38 38) u102 102),Z927,Z927⟩,⟨(R u29 Z1556 29),Z5425,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2591 49),Z6118,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3614,Z6983,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4004 u72 72),(R (R Z7336 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1161,(R Z4831 u72 72),Z1161,Z1161⟩,⟨Z1857,Z5572,Z1857,Z1857⟩,⟨Z2958,(R (R Z6468 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R Z347 u72 72),Z4247,(R (R Z7605 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1342,Z5112,Z1342,Z1342⟩,⟨Z2229,(R (R Z5722 u38 38) u102 102),Z2229,Z2229⟩,⟨Z3082,(R (R Z6647 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4491,(R (R Z7821 u44 44) u108 108),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1470 29),Z5232,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2424 109),Z5958,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3393,Z6848,Z3393,Z3393⟩⟩,⟨⟨(R Z984 u84 84),Z4676,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1594 93),Z5452,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2662,Z6154,Z2662,Z2662⟩,⟨Z3680,(R (R Z7018 u44 44) u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4043 u72 72),Z7496,(R u1 Z104 1)⟩,⟨Z1195,(R Z4857 u72 72),Z1195,Z1195⟩,⟨(R u39 Z1990 39),Z5601,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2989,Z6510,Z2989,Z2989⟩⟩,⟨⟨(R Z374 u16 16),Z4352,(R (R Z7653 u44 44) u108 108),(R Z374 u16 16)⟩,⟨Z1370,Z5137,Z1370,Z1370⟩,⟨(R u45 Z2306 45),(R (R Z5755 u38 38) u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3169 64),Z6718,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4533,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),Z5257,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),Z6006,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,Z6893,Z3462,Z3462⟩⟩,⟨⟨(R u20 Z1002 20),Z4728,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5478 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6262,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,⟨Z3739,Z7084,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4156 u38 38) u102 102),(R (R Z7524 u44 44) u108 108),(R u76 Z182 76)⟩,⟨(R u20 Z1218 20),(R Z4895 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5644,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3029,Z6548,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z486 76),Z4394,(R (R Z7712 u44 44) u108 108),(R u76 Z486 76)⟩,⟨Z1403,Z5173,Z1403,Z1403⟩,⟨(R u109 Z2326 109),(R (R Z5800 u38 38) u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3260 u128 128),(R (R Z6757 u44 44) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4572,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1509 29),Z5295,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),Z6058,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3542,Z6955,Z3542,Z3542⟩⟩,⟨⟨Z1091,(R Z4772 u72 72),Z1091,Z1091⟩,⟨(R Z1763 u102 102),(R (R Z5512 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2820 120),Z6380,(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3799,Z7112,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R (R Z7241 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1142,(R Z4815 u72 72),Z1142,Z1142⟩,⟨Z1830,(R (R Z5542 u38 38) u102 102),Z1830,Z1830⟩,⟨(R (R u120 Z2892 120) u128 128),Z6432,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z294 u72 72),Z4216,Z7576,(R Z294 u72 72)⟩,⟨Z1309,Z5096,Z1309,Z1309⟩,⟨(R Z2184 u108 108),Z5693,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3052,Z6614,Z3052,Z3052⟩⟩,⟨⟨(R u76 Z546 76),Z4452,(R (R Z7776 u44 44) u108 108),(R u76 Z546 76)⟩,⟨Z1440,Z5216,Z1440,Z1440⟩,⟨(R u45 Z2386 45),Z5856,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3328,(R (R Z6822 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4618 u38 38) u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1566 29),Z5430,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2605 113),Z6124,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,Z6988,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4015 u38 38) u72 72) u102 102),(R (R Z7355 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1171,(R Z4837 u72 72),Z1171,Z1171⟩,⟨(R Z1866 u108 108),Z5578,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2970,Z6476,Z2970,Z2970⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4252,(R (R Z7616 u44 44) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1351,Z5116,Z1351,Z1351⟩,⟨Z2233,Z5735,Z2233,Z2233⟩,⟨(R Z3100 u128 128),Z6658,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z618,Z4506,(R (R Z7830 u44 44) u108 108),Z618⟩,⟨(R u29 Z1476 29),(R (R Z5238 u38 38) u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2476 80),Z5976,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3413,Z6858,Z3413,Z3413⟩⟩,⟨⟨(R u20 Z990 20),Z4692,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u64 Z1624 64),Z5459,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2678 u84 84),Z6198,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3691,Z7023,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4048 u72 72),(R (R Z7505 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1199,(R Z4866 u72 72),Z1199,Z1199⟩,⟨(R u39 Z1999 39),(R (R Z5608 u38 38) u102 102),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2994,Z6518,Z2994,Z2994⟩⟩,⟨⟨(R Z379 u16 16),Z4363,(R (R Z7668 u44 44) u108 108),(R Z379 u16 16)⟩,⟨Z1382,Z5145,Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R (R Z5760 u38 38) u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3205 u128 128),Z6723,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z722,Z4542,Z722,Z722⟩,⟨(R u93 Z1497 93),Z5265,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z6014,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3467,Z6905,Z3467,Z3467⟩⟩,⟨⟨(R u20 Z1006 20),(R Z4751 u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R u120 Z2771 120),Z6278,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3759,Z7096,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4180,Z7535,(R u1 Z200 1)⟩,⟨(R u120 Z1236 120),(R Z4902 u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u109 Z2121 109),Z5651,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3033,Z6560,Z3033,Z3033⟩⟩,⟨⟨(R u76 Z498 76),Z4410,(R (R Z7716 u44 44) u108 108),(R u76 Z498 76)⟩,⟨Z1408,Z5178,Z1408,Z1408⟩,⟨(R u45 Z2332 45),(R (R Z5805 u38 38) u102 102),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3267 64),Z6795,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4586,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1529 93),Z5302,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2555 113),Z6068,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,Z6962,Z3566,Z3566⟩⟩,⟨⟨Z1108,(R Z4777 u72 72),Z1108,Z1108⟩,⟨Z1799,Z5520,Z1799,Z1799⟩,⟨(R Z2839 u103 103),Z6388,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3817,Z7120,Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R (R Z7130 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z1118,(R Z4799 u72 72),Z1118,Z1118⟩,⟨(R Z1813 u103 103),Z5527,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2873 120),Z6408,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4196,(R (R Z7550 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u29 Z1261 29),Z5061,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2156,Z5661,Z2156,Z2156⟩,⟨Z3041,Z6578,Z3041,Z3041⟩⟩,⟨⟨Z510,Z4419,Z7742,Z510⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨(R u109 Z2356 109),(R (R Z5814 u38 38) u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3276 64),Z6806,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4598 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5311,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2575,Z6080,Z2575,Z2575⟩,⟨Z3589,Z6971,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3994 u72 72),(R (R Z7273 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1147,(R Z4821 u72 72),Z1147,Z1147⟩,⟨Z1845,(R (R Z5556 u38 38) u102 102),Z1845,Z1845⟩,⟨(R u113 Z2933 113),Z6450,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,Z4231,Z7585,Z300⟩,⟨Z1323,Z5102,Z1323,Z1323⟩,⟨Z2189,Z5706,Z2189,Z2189⟩,⟨(R u64 Z3059 64),(R (R Z6632 u44 44) u108 108),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z564,Z4466,(R (R Z7797 u44 44) u108 108),Z564⟩,⟨(R u76 Z1449 76),Z5223,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5867,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3351,Z6831,Z3351,Z3351⟩⟩,⟨⟨(R u20 Z942 20),Z4662,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u93 Z1581 93),Z5440,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),Z6138,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,Z7003,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4028 u72 72),(R (R Z7379 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z1180,(R Z4846 u72 72),Z1180,Z1180⟩,⟨(R u109 Z1917 109),Z5586,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2979,Z6496,Z2979,Z2979⟩⟩,⟨⟨Z359,Z4326,(R (R Z7636 u44 44) u108 108),Z359⟩,⟨Z1357,Z5125,Z1357,Z1357⟩,⟨(R Z2239 u108 108),Z5744,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6676,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4519 u38 38) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5246,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),Z5988,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,(R (R Z6867 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z995 20),Z4704,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u80 Z1646 80),Z5467,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2719 113),Z6210,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3716,Z7057,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,Z7510,(R u65 Z129 65)⟩,⟨Z1204,(R (R (R Z4873 u38 38) u72 72) u102 102),Z1204,Z1204⟩,⟨Z2030,(R (R Z5619 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2999,Z6536,Z2999,Z2999⟩⟩,⟨⟨Z455,Z4374,Z7688,Z455⟩,⟨Z1392,Z5156,Z1392,Z1392⟩,⟨(R u109 Z2319 109),Z5782,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z6734,Z3211,Z3211⟩⟩,⟨⟨(R Z748 u16 16),Z4551,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z5275,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z6034,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3528,(R (R Z6925 u44 44) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4759 u38 38) u72 72) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1752,Z5498,Z1752,Z1752⟩,⟨Z2787,Z6358,Z2787,Z2787⟩,⟨Z3765,Z7102,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R (R Z7154 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1124,(R (R (R Z4804 u38 38) u72 72) u102 102),Z1124,Z1124⟩,⟨Z1818,(R (R Z5533 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u120 Z2882 120),Z6416,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z247,Z4202,Z7567,Z247⟩,⟨(R u93 Z1281 93),Z5068,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,(R (R Z5673 u38 38) u102 102),Z2170,Z2170⟩,⟨Z3045,Z6588,Z3045,Z3045⟩⟩,⟨⟨(R Z536 u12 12),Z4432,(R (R Z7750 u44 44) u108 108),(R Z536 u12 12)⟩,⟨(R u20 Z1418 20),Z5208,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2362 109),Z5844,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3318,Z6812,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4604 u38 38) u102 102),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1553,Z5420,Z1553,Z1553⟩,⟨(R u49 Z2587 49),Z6102,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3595,Z6976,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4001 u72 72),(R (R Z7325 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1155,(R Z4826 u72 72),Z1155,Z1155⟩,⟨Z1851,Z5569,Z1851,Z1851⟩,⟨Z2946,Z6460,Z2946,Z2946⟩⟩,⟨⟨(R u39 Z310 39),Z4242,Z7592,(R u39 Z310 39)⟩,⟨Z1330,Z5108,Z1330,Z1330⟩,⟨(R Z2212 u44 44),(R (R Z5718 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3067,(R (R Z6640 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4478 u38 38) u102 102),(R (R Z7801 u44 44) u108 108),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1458 76),Z5228,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2412 109),Z5939,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3373,Z6840,Z3373,Z3373⟩⟩,⟨⟨Z980,Z4668,Z980,Z980⟩,⟨(R u93 Z1591 93),(R (R Z5445 u38 38) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2649 u56 56),Z6146,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3647,Z7014,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4039 u72 72),Z7490,(R u1 Z99 1)⟩,⟨Z1187,(R Z4852 u72 72),Z1187,Z1187⟩,⟨(R u39 Z1983 39),Z5596,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2986,Z6502,Z2986,Z2986⟩⟩,⟨⟨Z366,(R (R Z4336 u38 38) u102 102),Z7641,Z366⟩,⟨Z1362,Z5133,Z1362,Z1362⟩,⟨(R u45 Z2299 45),Z5751,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6713,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z688,Z4530,Z688,Z688⟩,⟨(R u93 Z1490 93),Z5253,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),Z5998,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,Z6888,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z999 20),Z4723,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5474 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2752,Z6252,Z2752,Z2752⟩,⟨Z3724,Z7066,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4152,Z7517,(R u20 Z160 20)⟩,⟨(R u20 Z1212 20),(R Z4886 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2048,(R (R Z5624 u38 38) u102 102),Z2048,Z2048⟩,⟨Z3018,(R (R Z6543 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z476,Z4384,Z7699,Z476⟩,⟨Z1400,(R (R Z5162 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u109 Z2323 109),(R (R Z5796 u38 38) u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3255,Z6740,Z3255,Z3255⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4555 u38 38) u102 102),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5282 u38 38) u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2532 49),Z6052,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3538,Z6950,Z3538,Z3538⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4769 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1760 u102 102),Z5506,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 Z2815 120),Z6368,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3793,Z7109,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,Z7215,(R u65 Z28 65)⟩,⟨Z1134,(R Z4811 u72 72),Z1134,Z1134⟩,⟨Z1824,Z5539,Z1824,Z1824⟩,⟨(R u120 Z2889 120),Z6426,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z273 u38 38),Z4208,Z7572,(R Z273 u38 38)⟩,⟨(R u93 Z1293 93),Z5088,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2181,(R (R Z5678 u38 38) u102 102),Z2181,Z2181⟩,⟨Z3049,(R (R Z6602 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨(R u76 Z543 76),Z4442,(R (R Z7769 u44 44) u108 108),(R u76 Z543 76)⟩,⟨Z1426,Z5212,Z1426,Z1426⟩,⟨(R u45 Z2383 45),Z5852,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,Z6819,Z3325,Z3325⟩⟩,⟨⟨Z928,(R (R Z4614 u38 38) u102 102),Z928,Z928⟩,⟨(R u29 Z1557 29),Z5426,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2602 113),Z6119,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,Z6984,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4006 u72 72),Z7339,(R u65 Z65 65)⟩,⟨Z1167,(R Z4833 u72 72),Z1167,Z1167⟩,⟨Z1860,Z5574,Z1860,Z1860⟩,⟨Z2959,Z6470,Z2959,Z2959⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4248,Z7606,(R (R Z348 u72 72) u103 103)⟩,⟨Z1344,Z5113,Z1344,Z1344⟩,⟨Z2230,(R (R Z5723 u38 38) u102 102),Z2230,Z2230⟩,⟨Z3087,(R (R Z6648 u44 44) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z605 76),Z4494,(R (R Z7823 u44 44) u108 108),(R u76 Z605 76)⟩,⟨(R u29 Z1472 29),Z5233,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2435,Z5960,Z2435,Z2435⟩,⟨Z3395,(R (R Z6849 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R Z985 u84 84),Z4686,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1595 93),(R (R Z5455 u38 38) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2665 120),Z6156,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3682,(R (R Z7019 u44 44) u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4044 u72 72),Z7498,(R u65 Z115 65)⟩,⟨Z1196,(R Z4858 u72 72),Z1196,Z1196⟩,⟨(R u39 Z1993 39),Z5603,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2990,Z6512,Z2990,Z2990⟩⟩,⟨⟨(R Z375 u16 16),Z4358,Z7655,(R Z375 u16 16)⟩,⟨Z1374,(R (R Z5139 u38 38) u102 102),Z1374,Z1374⟩,⟨(R u45 Z2307 45),(R (R Z5756 u38 38) u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 Z3173 64),Z6719,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z696,Z4534,Z696,Z696⟩,⟨(R u93 Z1494 93),(R (R Z5259 u38 38) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),Z6008,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,(R (R Z6894 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u20 Z1003 20),Z4730,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5479 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2762 120),(R (R Z6266 u44 44) u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3741,(R (R Z7088 u44 44) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4170,(R (R Z7532 u44 44) u108 108),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1225 u56 56),(R Z4896 u72 72),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u45 Z2084 45),Z5645,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3030,Z6552,Z3030,Z3030⟩⟩,⟨⟨(R u76 Z488 76),Z4396,(R (R Z7713 u44 44) u108 108),(R u76 Z488 76)⟩,⟨Z1404,Z5175,Z1404,Z1404⟩,⟨(R u109 Z2328 109),(R (R Z5801 u38 38) u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3261 u128 128),(R (R Z6772 u44 44) u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4578,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1510 29),Z5296,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2552 113),Z6060,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3547,Z6956,Z3547,Z3547⟩⟩,⟨⟨Z1095,(R Z4773 u72 72),Z1095,Z1095⟩,⟨Z1765,Z5516,Z1765,Z1765⟩,⟨(R u120 Z2822 120),Z6382,(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3811,Z7115,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3978 u72 72),(R (R Z7250 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1143,(R Z4816 u72 72),Z1143,Z1143⟩,⟨Z1831,Z5546,Z1831,Z1831⟩,⟨(R u49 Z2895 49),Z6434,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4218 u38 38) u102 102),Z7580,(R (R Z295 u72 72) u102 102)⟩,⟨Z1310,Z5097,Z1310,Z1310⟩,⟨(R Z2185 u108 108),Z5699,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u64 Z3053 64),Z6618,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4458,(R (R Z7777 u44 44) u108 108),(R u76 Z547 76)⟩,⟨(R u76 Z1442 76),Z5217,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5860,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3333,Z6823,Z3333,Z3333⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4619 u38 38) u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1567 29),Z5431,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2612 113),Z6126,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3619,(R (R Z6994 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4016 u38 38) u72 72) u102 102),(R (R Z7363 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z1172,(R Z4838 u72 72),Z1172,Z1172⟩,⟨Z1867,Z5579,Z1867,Z1867⟩,⟨Z2973,Z6478,Z2973,Z2973⟩⟩,⟨⟨(R Z352 u103 103),Z4314,Z7618,(R Z352 u103 103)⟩,⟨Z1353,(R (R Z5118 u38 38) u102 102),Z1353,Z1353⟩,⟨Z2235,Z5736,Z2235,Z2235⟩,⟨(R (R Z3101 u108 108) u128 128),Z6660,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4507,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),Z5240,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5978,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3422,(R (R Z6863 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u20 Z991 20),Z4698,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1627 u16 16),Z5461,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2682 49),Z6200,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3707,Z7024,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,Z7506,(R u65 Z125 65)⟩,⟨Z1200,(R Z4867 u72 72),Z1200,Z1200⟩,⟨(R u39 Z2000 39),Z5612,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2995,Z6520,Z2995,Z2995⟩⟩,⟨⟨(R u1 Z408 1),Z4366,(R (R Z7669 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1383,Z5146,Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z5769,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3206 u128 128),(R (R Z6724 u44 44) u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z724,Z4544,Z724,Z724⟩,⟨(R u93 Z1498 93),Z5266,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),Z6016,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,Z6909,Z3496,Z3496⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4753 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1733 u38 38),Z5493,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u120 Z2773 120),Z6350,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3761,Z7098,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4186,(R (R Z7539 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R u120 Z1242 120),(R Z4903 u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2122 109),Z5652,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3034,Z6564,Z3034,Z3034⟩⟩,⟨⟨(R u76 Z499 76),Z4414,Z7720,(R u76 Z499 76)⟩,⟨Z1409,Z5180,Z1409,Z1409⟩,⟨(R u45 Z2333 45),(R (R Z5806 u38 38) u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3268 64),(R (R Z6799 u44 44) u108 108),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4588,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1530 93),Z5304,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2556 113),Z6070,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3572,Z6963,Z3572,Z3572⟩⟩,⟨⟨Z1111,(R Z4779 u72 72),Z1111,Z1111⟩,⟨Z1800,Z5521,Z1800,Z1800⟩,⟨(R u120 Z2867 120),Z6396,(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3823,(R (R Z7121 u44 44) u108 108),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36564 ok36564)
