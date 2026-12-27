import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s29093 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408183) (lf 828753594659766310) (lf 286739)) (node (lf 3825524773) (lf 98965710602256) (lf 3825524773) (lf 3825524773)) (node (lf 8412670172895966150788) (lf 8264961095818015064110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12987084341976450695256) (lf 6789149491433807593480) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 110510650499207) (lf 3408225) (lf 7969930297422576746566) (lf 110510650499207)) (node (lf 131403384971407) (lf 6641539518842936737816) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710789) (lf 9371900864724097204300) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 882782497342357516) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750792) (lf 10201096216) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101717107859607) (lf 109962706092076) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 936833944711200790) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 972858889278455828) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945346069) (lf 1144021518340046878) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 8264925058224903012382) (lf 12685058221) (lf 12685058221)) (node (lf 119311441666201) (lf 936856485035114564) (lf 119311441666201) (lf 119311441666201)) (node (lf 70927023792239) (lf 127555697705016) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 972868787567788070) (lf 7158066364012550996100)) (node (lf 7046897713) (lf 6420241635954756255760) (lf 7046897713) (lf 7046897713)) (node (lf 48933703852103) (lf 9371954891426951331886) (lf 48933703852103) (lf 48933703852103)) (node (lf 876611) (lf 7969822176946659196936) (lf 876611) (lf 876611))) (node (node (lf 42334217707533) (lf 3195253) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362477613) (lf 7379481339386699038744) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323589) (lf 85221279006728) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 114358739402766) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 105565196386356) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406036) (lf 14496784472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007221) (lf 8560226080294565445652) (lf 2007221) (lf 2007221))) (node (node (lf 119307280490633) (lf 900818892459933748) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575583) (lf 7527172388865490616350) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 114359612211280) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 127557308317776) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 1044943972181000240) (lf 11074117765)) (node (lf 59926672416805) (lf 7527082309176361648144) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135164195684672269221896) (lf 7527136373262611120182) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 8781623031379431981064) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603766799) (lf 3473791) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 8264961083723387158552) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322848423588385046542) (lf 738675560569667598) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1941709) (lf 1044913185855242254) (lf 1941709) (lf 1941709))) (node (node (lf 954862087250813060) (lf 13423108168) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622745) (lf 116561118134336) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038389123694614) (lf 1107975678689460260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 7674728322658879438870) (lf 17114783975) (lf 17114783975))) (node (node (lf 86441664369572064459407374) (lf 1008911880586788928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 7084360466799689891884) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321749) (lf 6789068426640514777096) (lf 6510321749) (lf 6510321749)) (node (lf 3490065) (lf 16509829238) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 8560262128882793775160) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 9371900831738748370960) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 7822338327135587500096) (lf 119311039013001) (lf 119311039013001)) (node (lf 15369543845) (lf 90169349013516) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 810737552788455440) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 9371909843336049639448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206733) (lf 85222083657748) (lf 15101206733) (lf 15101206733)) (node (lf 1144045712696983726) (lf 9932505108) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118207768879239) (lf 17046986878) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 123159664394326) (lf 1548459) (lf 1548459)) (node (lf 48934106603545) (lf 108859906113584) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443449529) (lf 114360350015526) (lf 16443449529) (lf 16443449529))) (node (node (lf 125906229436549) (lf 1008922877850550356) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 7822338316140471222316) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 101164197019656) (lf 6376054815) (lf 6376054815)) (node (lf 3440941) (lf 7969822192339821985828) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1044926379994775590) (lf 1204357)) (node (lf 3288653833) (lf 112159850332176) (lf 3288653833) (lf 3288653833)) (node (lf 127008023060679) (lf 7896071250339426730030) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179345) (lf 8560036922513145774088) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 684626317392527492) (lf 3514795) (lf 936857582734803014) (lf 684626317392527492)) (node (lf 855780147877691534) (lf 7822131139562495524888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59929625501773) (lf 698140414741495816) (lf 59929625501773) (lf 59929625501773)) (node (lf 15638257865) (lf 1107962482066325516) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697043081) (lf 810737553325326360) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968418967) (lf 123156845821996) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972254741) (lf 11007123492) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 1107966880112836628) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 864785697394393132) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 7527082316872943042590) (lf 4362592311) (lf 4362592311)) (node (lf 123709622493337) (lf 936857584546742342) (lf 123709622493337) (lf 123709622493337)) (node (lf 115457101795695841518534718) (lf 114362363281476) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 936849882931986480) (lf 1409392645)) (node (lf 1400875) (lf 7379472327789397770256) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 7527136372163099492404) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990885) (lf 7969876220142187741192) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743115) (lf 3228023) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 8264925054926368129048) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 738675560435449868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639370194860933164) (lf 135249460641806) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 46732801155093) (lf 11677491246) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 117659824472116) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 15973179502) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 91269531746326) (lf 16443547829) (lf 16443547829))) (node (node (lf 7969822186296669536392) (lf 1144013272338382900) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325175) (lf 7896125284738862252062) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 1099009161364930670) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 127557845188696) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 114357799878704) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 7084369458605781860368) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035271) (lf 7896107283534492270646) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 1062924287440945160) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154370575) (lf 3244417) (lf 3154370575) (lf 3154370575)) (node (lf 93091568025198314593222676) (lf 7896071238244798824472) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 882790748645785614) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 936826796409225230) (lf 15906676909) (lf 15906676909))) (node (node (lf 30238650343447) (lf 13690830915) (lf 30238650343447) (lf 30238650343447)) (node (lf 499763) (lf 112163608428616) (lf 499763) (lf 499763)) (node (lf 135804116164807) (lf 882796796832153638) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 8560226081394077073430) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581552459918) (lf 918844280247222339) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953567416) (lf 9371756731943835041836) (lf 12953567416) (lf 12953567416)) (node (lf 15101305037) (lf 7969660047360073564168) (lf 15101305037) (lf 15101305037)) (node (lf 3375385) (lf 7969741127546529169444) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 8560181070686570725444) (lf 11208351879)) (node (lf 26941189349391) (lf 95667712540696) (lf 26941189349391) (lf 26941189349391)) (node (lf 7969930299079227113608) (lf 7896161332227578953792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 114358605185036) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898509) (lf 900809545336029200) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772698647) (lf 100066161770526) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027399313) (lf 936833944576983060) (lf 14027399313) (lf 14027399313)) (node (lf 15906709713) (lf 114359142055956) (lf 15906709713) (lf 15906709713))) (node (node (lf 100615985488007) (lf 783713201077731358) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 6641602572536254922782) (lf 1564827) (lf 1564827)) (node (lf 53332287332425) (lf 130852286480432) (lf 53332287332425) (lf 53332287332425)) (node (lf 135256306548920) (lf 13153894448) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1026919682161262724) (lf 1144031966183538774) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 9371900847131911159852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321431) (lf 118756383326216) (lf 15101321431) (lf 15101321431)) (node (lf 3408175) (lf 7969876235535350530084) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 8560118003799113007142) (lf 1204359)) (node (lf 7046750217) (lf 139647641436176) (lf 7046750217) (lf 7046750217)) (node (lf 1035937878814244998) (lf 7822320302841473335342) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123709958095056) (lf 891787497708060680) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 900803498022609030) (lf 3211625) (lf 9003056051943247773766) (lf 900803498022609030)) (node (lf 1071961176664227982) (lf 6641602569237720039448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 85221278351368) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908937) (lf 8707836057283482812428) (lf 1908937) (lf 1908937))) (node (node (lf 114358941237388) (lf 918817891968114712) (lf 114358941237388) (lf 114358941237388)) (node (lf 9076653869361651925158) (lf 105564793733166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 1007664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724904574675183108148) (lf 8560117993903508357140) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10330573028832560988180) (lf 954870334929666092) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228309039) (lf 7084369466302363254814) (lf 4228309039) (lf 4228309039)) (node (lf 15101272265) (lf 1044943975603830854) (lf 15101272265) (lf 15101272265)) (node (lf 140203706269886) (lf 135253084520516) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 1098979471933243440) (lf 4630683653)) (node (lf 15772000427) (lf 9371720687753653223440) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 9371846808334429126708) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 7969885227341442498568) (lf 1892547) (lf 1892547))) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 7527082313574408159256) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 891797947766325260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941739) (lf 6789140487533087719438) (lf 1941739) (lf 1941739))) (node (node (lf 99516071190661) (lf 13087703092) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 109963377180726) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426915254295) (lf 747687708499165220) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975031351) (lf 118757322850326) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302683) (lf 900825489529700416) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 9371909846634584522782) (lf 1581121) (lf 1581121)) (node (lf 1827027) (lf 6789032397843495747592) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 135255500439656) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 127551939608624) (lf 1543577607)) (node (lf 130303739125925) (lf 8264961079325340647440) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 8265060179407863906358) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 5534689831825006821388) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938927759) (lf 9664225296) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 7822320290746845429784) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 1044920335231418382) (lf 6510223433) (lf 6510223433)) (node (lf 8523735087) (lf 675621311187435540) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546404981246148614) (lf 14228676692) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516147) (lf 139651399532616) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 1044926383417786406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896681) (lf 101166076067876) (lf 16577896681) (lf 16577896681))) (node (node (lf 1351843) (lf 1008916278633300040) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 1810637) (lf 7231799291609604079624) (lf 1810637) (lf 1810637)) (node (lf 3440927) (lf 828752495148138532) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 7969930296323065118788) (lf 13356032135)) (node (lf 61026049777679) (lf 109961363914776) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443753096) (lf 9371909865326282195008) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 135249326424076) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 918841536031588368) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855654) (lf 116558836432926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 10403102742) (lf 5839167571) (lf 5839167571)) (node (lf 15973843152) (lf 9933160468) (lf 15973843152) (lf 15973843152))) (node (node (lf 7895918115861830975622) (lf 878301993499017246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855787295240175770) (lf 8264916051025648255006) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 12691760790363645214744) (lf 882806692436803640) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 15570108464) (lf 1040507) (lf 1040507))) (node (node (lf 100617059360903) (lf 6420151563962208682000) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 7379508373079091216430) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 9127854088) (lf 14967038111) (lf 14967038111)) (node (lf 3522863) (lf 8560181053094384680996) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 891803994274971686) (lf 1335435)) (node (lf 3825508361) (lf 6715326490739862650896) (lf 3825508361) (lf 3825508361)) (node (lf 44535120453701) (lf 8265060175009817395246) (lf 44535120453701) (lf 44535120453701)) (node (lf 876645) (lf 74775381016584) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3260781) (lf 8707908156658962727000) (lf 11476787339)) (node (lf 26941189365777) (lf 9371720692151699734552) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114947084) (lf 972862740790706184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 9529851918) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 1008895936929988632) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 117659421818926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 13288128539) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 8560172037099036901396) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307280507029) (lf 864786796906020910) (lf 119307280507029) (lf 119307280507029)) (node (lf 8523341871) (lf 7527136360068471586846) (lf 8523341871) (lf 8523341871)) (node (lf 778333) (lf 1044949473161969744) (lf 778333) (lf 778333)) (node (lf 211114890362944) (lf 127556637229126) (lf 211114890362944) (lf 211114890362944)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 1044942872669356080) (lf 10000343173)) (node (lf 1417261) (lf 7527055287578597376016) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 8265105214304626065460) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925283) (lf 8560226073697495678984) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401546) (lf 3359103) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929043885775664726162) (lf 9371756720948718764056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747471) (lf 1044920335097200652) (lf 7449747471) (lf 7449747471)) (node (lf 15906726061) (lf 828740400520232974) (lf 15906726061) (lf 15906726061))) (node (node (lf 954846693886673028) (lf 12885426211) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953526455) (lf 123157516910646) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151174) (lf 891802896575283236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798732086115580952630) (lf 972859988790083606) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10551816850382935736334) (lf 954868685058244672) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806492703664705601592) (lf 7895990184446622285868) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1728667) (lf 639585917098639368) (lf 1728667) (lf 1728667)) (node (lf 3293453) (lf 135255903092846) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3473749) (lf 7969876246530466807864) (lf 4764852231)) (node (lf 846771849111306380) (lf 8265006115321614434320) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 9371954895824997842998) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 6789068428839538032652) (lf 15906676933) (lf 15906676933))) (node (node (lf 711647915559436422) (lf 774708755769425936) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 6936804533563976614036) (lf 9371864807339775852568) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 10403086356) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040911023) (lf 8707538824106122330132) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421443301511) (lf 15033172003) (lf 87421443301511) (lf 87421443301511)) (node (lf 417835) (lf 139651667968076) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 101165472088112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798329) (lf 129753378816036) (lf 16577798329) (lf 16577798329))) (node (node (lf 3557138469) (lf 963882476215304259) (lf 3557138469) (lf 3557138469)) (node (lf 1630403) (lf 9371810775139363586092) (lf 1630403) (lf 1630403)) (node (lf 8523620447) (lf 9076473698983914684424) (lf 8523620447) (lf 8523620447)) (node (lf 3309861) (lf 1044925280483147812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 8560262135479863541828) (lf 40133852274697)) (node (lf 91277957943850287122169870) (lf 123155503644696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 7896161336625625464904) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 7969732107153134878732) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035244958226898321416) (lf 1008895936393117712) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93696104730988573316399126) (lf 95669054717996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309199059) (lf 85222217875478) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 7969732111551181389844) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551422750854) (lf 918841536971112478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 7379481342685233922078) (lf 4094074925) (lf 4094074925)) (node (lf 119311441764553) (lf 1107986673805738040) (lf 119311441764553) (lf 119311441764553)) (node (lf 16376365244) (lf 1048624) (lf 16376365244) (lf 16376365244))) (node (node (lf 1035923583015338118) (lf 9371630615761105649680) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172896167502018) (lf 7084369475098456277038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 70925010329681) (lf 7969732104954111623176) (lf 70925010329681) (lf 70925010329681)) (node (lf 3473717) (lf 8781623046772594769956) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 882796790993518630) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 100065222246416) (lf 2617548809) (lf 2617548809)) (node (lf 1630279) (lf 9371765740242601426990) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450695248) (lf 7231871349203642138632) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 84122371432581) (lf 3440993) (lf 8560226107782356140102) (lf 84122371432581)) (node (lf 105015105872015) (lf 7084261376612771282968) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710733) (lf 9371909871923351961676) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 891789696731316236) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605734408) (lf 13087473688) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135802102669479) (lf 112161729380396) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 1044920335768289302) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 1044916484390125588) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 783720904101576748) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548469) (lf 9371729702649489375262) (lf 1548469) (lf 1548469)) (node (lf 14564384921) (lf 972885282054144068) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634747998) (lf 135252279214136) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 872488965) (lf 3547567) (lf 1044926381605847078) (lf 872488965)) (node (lf 7046832137) (lf 6641602564839673528336) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874311) (lf 7896026217641687826484) (lf 57729796874311) (lf 57729796874311)) (node (lf 942147) (lf 8560117987306438590472) (lf 942147) (lf 942147))) (node (node (lf 42334217674757) (lf 3228021) (lf 42334217674757) (lf 42334217674757)) (node (lf 3288702993) (lf 7527055291976643887128) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 698136016963354636) (lf 114912724033677) (lf 114912724033677)) (node (lf 59930564993069) (lf 118756785979406) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 109963242962996) (lf 4362543159) (lf 4362543159)) (node (lf 9002984002601856041108) (lf 14496522328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547829) (lf 8560262109091584475156) (lf 16443547829) (lf 16443547829))) (node (node (lf 119309428007049) (lf 918833290969448500) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114341567) (lf 7822320294045380313118) (lf 17114341567) (lf 17114341567)) (node (lf 679963) (lf 1044953871208480856) (lf 679963) (lf 679963)) (node (lf 3391749) (lf 130855843250256) (lf 3391749) (lf 3391749)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 108860241657904) (lf 13221601413)) (node (lf 59926672416781) (lf 7822230214356251344912) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125765) (lf 8265006136212335362102) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258181) (lf 9076770936559321677832) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080514063) (lf 3506559) (lf 2080514063) (lf 2080514063)) (node (lf 93089501971846011145191444) (lf 9371765728147973521432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407054862) (lf 747682759824424974) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1941677) (lf 1062927584633159694) (lf 1941677) (lf 1941677))) (node (node (lf 1237015) (lf 13422362691) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 117660629778496) (lf 12953526425) (lf 12953526425)) (node (lf 119311441748119) (lf 90170356400164) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 8560172038198548529174) (lf 17114783959) (lf 17114783959))) (node (node (lf 855771350710796430) (lf 1008913531800387648) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 7527082324569524437036) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321741) (lf 7231790284410349322248) (lf 6510321741) (lf 6510321741)) (node (lf 3522833) (lf 747687701318516772) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 972878683172438072) (lf 11208302727)) (node (lf 1062952877763625100) (lf 9371954874934276915216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107132035209) (lf 7896125303430559924288) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 91268860657676) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187857) (lf 819744752043212816) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 94568603549726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556881) (lf 828743699054944276) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040960233) (lf 101165002326036) (lf 16040960233) (lf 16040960233))) (node (node (lf 118209782161559) (lf 17046683715) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548443) (lf 139652339056726) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 114359611818032) (lf 53332287348809) (lf 53332287348809)) (node (lf 15638143161) (lf 127554489745446) (lf 15638143161) (lf 15638143161))) (node (node (lf 810742502000967812) (lf 1144030862041055299) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042086981) (lf 8265060173910305767468) (lf 55531042086981) (lf 55531042086981)) (node (lf 1040479) (lf 107761266884616) (lf 1040479) (lf 1040479)) (node (lf 3506477) (lf 8560118002699601379364) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 91268055433254) (lf 1335429)) (node (lf 7046832167) (lf 116557896908816) (lf 7046832167) (lf 7046832167)) (node (lf 118210990497927) (lf 8265006131814288850990) (lf 118210990497927) (lf 118210990497927)) (node (lf 123709890961617) (lf 747672313524437000) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 8560262136579375169606) (lf 7379382255801213173892)) (node (lf 1071961176664260774) (lf 8264852997332330070040) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132727140365) (lf 10402988040) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638257865) (lf 8560117989505461846028) (lf 15638257865) (lf 15638257865))) (node (node (lf 79724123619464) (lf 878301993096364056) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802505322647) (lf 139649520484396) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327403610133) (lf 11140382747) (lf 64327403610133) (lf 64327403610133)) (node (lf 64329148440629) (lf 81372450783252) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 48929945329673) (lf 900814494413422636) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 7822230222052832739358) (lf 4362592303) (lf 4362592303)) (node (lf 14564368585) (lf 972886377069330459) (lf 14564368585) (lf 14564368585)) (node (lf 140204243271902) (lf 118760409858116) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 972878680487821360) (lf 2483134469)) (node (lf 3154485291) (lf 7527046280379342618640) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 8560172030501967134728) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787531) (lf 3252619) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691421747) (lf 9371729699350954491928) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 747682759690207244) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 9530507278) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46732801122309) (lf 13087653934) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737953542169) (lf 123157382692916) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106587207) (lf 16510050422) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443416757) (lf 10066722838) (lf 16443416757) (lf 16443416757))) (node (node (lf 972878684850667656) (lf 864791194952532022) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819226783) (lf 9371864810638310735902) (lf 12819226783) (lf 12819226783)) (node (lf 1810643) (lf 5460866824533992112136) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 130856380121176) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 3440975) (lf 1044953867785797680) (lf 7231862348606289805445)) (node (lf 90673421184014633310388236) (lf 7379517363785671557136) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614601) (lf 9371846809433940754486) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 1071931486695702536) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365067) (lf 734170311808974864) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740197) (lf 8265006119719660945432) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 891797947900542990) (lf 5436448841) (lf 5436448841)) (node (lf 15906480301) (lf 972855593428254734) (lf 15906480301) (lf 15906480301))) (node (node (lf 47830836387863) (lf 13691805772) (lf 47830836387863) (lf 47830836387863)) (node (lf 499755) (lf 116561655005256) (lf 499755) (lf 499755)) (node (lf 135804653068487) (lf 891803996086911014) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577650871) (lf 972859991474765846) (lf 16577650871) (lf 16577650871))) (node (node (lf 8191210140077751713934) (lf 918844288233209928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953551032) (lf 7084369473998944649260) (lf 12953551032) (lf 12953551032)) (node (lf 1843421) (lf 8559955857719852957704) (lf 1843421) (lf 1843421)) (node (lf 3424537) (lf 8560036937906308562980) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 9002902928456405270596) (lf 13355835527)) (node (lf 26941189316623) (lf 98966247473176) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 8265096213702441074752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986864231) (lf 118756651761676) (lf 7986864231) (lf 7986864231))) (node (node (lf 26939175854089) (lf 900799095143686160) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424767508503) (lf 105563719991326) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206673) (lf 1044920335634071572) (lf 15101206673) (lf 15101206673)) (node (lf 130857723298000) (lf 118757188632596) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 118208171532423) (lf 878297595452440606) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 7084324430306089467934) (lf 1466539) (lf 1466539)) (node (lf 53332287332377) (lf 134150821412912) (lf 53332287332377) (lf 53332287332377)) (node (lf 1108019664322756792) (lf 13288128560) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 8412526040113556504708) (lf 83572547584016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 8265105209906579554348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114603743) (lf 127552476479496) (lf 17114603743) (lf 17114603743)) (node (lf 3440943) (lf 8560172045895129923620) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 828753599491670054) (lf 1335431)) (node (lf 3825606693) (lf 6346391609265000529936) (lf 3825606693) (lf 3825606693)) (node (lf 8486466154191170060422) (lf 8265042160611307880494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709958062288) (lf 936823494652854280) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 900803498022609028) (lf 3309929) (lf 9076843028238220197958) (lf 900803498022609028)) (node (lf 8781505959233624260750) (lf 6715389545532692463640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 828747552714588168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 82472901722126) (lf 1925227) (lf 1925227))) (node (node (lf 114358941237384) (lf 954852741401444376) (lf 114358941237384) (lf 114358941237384)) (node (lf 9076653869361651925142) (lf 109962840309806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 12349300792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007283) (lf 7305793440084505690132) (lf 2007283) (lf 2007283))) (node (node (lf 10330573028832560988168) (lf 963877534184423468) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228309023) (lf 7379517371482252951582) (lf 4228309023) (lf 4228309023)) (node (lf 15101272217) (lf 1071965573368102982) (lf 15101272217) (lf 15101272217)) (node (lf 1148553160883421374) (lf 13154385988) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 891820483057057840) (lf 4630814725)) (node (lf 11745452171) (lf 6641611572038928285712) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 7822338320538517733428) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892515) (lf 8560181037701221892104) (lf 1892515) (lf 1892515))) (node (node (lf 774698310208405636) (lf 3187075) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 7822230218754297856024) (lf 12282388627) (lf 12282388627)) (node (lf 5436432455) (lf 936833944040112140) (lf 5436432455) (lf 5436432455)) (node (lf 15906726093) (lf 7969732108252646506510) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108257235077) (lf 12215148598) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107974297) (lf 112162400469046) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426781003847) (lf 90170355744804) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798732086116386390102) (lf 130851950936086) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1269907) (lf 900827140743299136) (lf 1269907) (lf 1269907)) (node (lf 70922862534705) (lf 6715398563727063498796) (lf 70922862534705) (lf 70922862534705)) (node (lf 1827019) (lf 7969624018563054534664) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 15570305128) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 130850474541104) (lf 2617319431)) (node (lf 103915460010125) (lf 7379562399781945344016) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013061) (lf 7896161326730020814902) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241477) (lf 81373255860236) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 13087408144) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 9371846792941266337816) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 1071941932995690510) (lf 5436416017) (lf 5436416017)) (node (lf 17114718443) (lf 7231799298206673846292) (lf 17114718443) (lf 17114718443))) (node (node (lf 87421443301523) (lf 14362632278) (lf 87421443301523) (lf 87421443301523)) (node (lf 516139) (lf 116561923440716) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 1071947981182058534) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896665) (lf 108862657576996) (lf 16577896665) (lf 16577896665))) (node (node (lf 1368227) (lf 1144024269602144328) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 7822284272944942678060) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 7674521149379438624776) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 882795691481890852) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3391835) (lf 8560226106682844512324) (lf 1122313)) (node (lf 91276186993368266130636814) (lf 112160387203096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 630859) (lf 7822338331533634011208) (lf 630859) (lf 630859)) (node (lf 16577798375) (lf 9396289548) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361882121) (lf 954870333050617872) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 117658348077086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7718215763) (lf 10067337238) (lf 7718215763) (lf 7718215763)) (node (lf 15973810384) (lf 6125057704176870785044) (lf 15973810384) (lf 15973810384))) (node (node (lf 7896026205551489900690) (lf 878307491057238046) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548349) (lf 9371720695450234617886) (lf 1548349) (lf 1548349)) (node (lf 12691792317210438467608) (lf 891813891691561016) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443613373) (lf 15838576688) (lf 16443613373) (lf 16443613373))) (node (node (lf 127005875364007) (lf 6641512492847125954576) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 7527082325669036064814) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 6125057697579801018376) (lf 17114587295) (lf 17114587295)) (node (lf 3375413) (lf 891802894763343908) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 7969930279830390702118) (lf 1597579)) (node (lf 7046897701) (lf 7084261372214724771856) (lf 7046897701) (lf 7046897701)) (node (lf 48933166964805) (lf 9371864819434403758126) (lf 48933166964805) (lf 48933166964805)) (node (lf 827459) (lf 7231952413996934955016) (lf 827459) (lf 827459))) (node (node (lf 13624270987) (lf 3309933) (lf 13624270987) (lf 13624270987)) (node (lf 4362477615) (lf 6641611576436974796824) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114897932) (lf 1044920334828765192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 101164599672846) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 123156980039726) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 13288824902) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 7674737328758622568468) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094462601) (lf 878307492130979886) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341855) (lf 7822284265248361283614) (lf 8523341855) (lf 8523341855)) (node (lf 761939) (lf 1071971070926241872) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 130855172161606) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 107760730013744) (lf 11074084997)) (node (lf 26941055131685) (lf 7822203192758487072784) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 9371909858729212428340) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990819) (lf 936823497874341896) (lf 1990819) (lf 1990819))) (node (node (lf 918828891447050372) (lf 3383707) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 7084369463003828371480) (lf 1482805) (lf 1482805)) (node (lf 7449698375) (lf 1071941932861472780) (lf 7449698375) (lf 7449698375)) (node (lf 1941733) (lf 882783596853985294) (lf 1941733) (lf 1941733))) (node (node (lf 954862087250813074) (lf 12886237248) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416639129) (lf 139650191573046) (lf 12416639129) (lf 12416639129)) (node (lf 103366625961301253300994070) (lf 972867689868099620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783987) (lf 7305739397988488773654) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960965571011592206) (lf 954868679756505152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806492703664705601584) (lf 8264925065921484406828) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1663131) (lf 81372987424776) (lf 1663131) (lf 1663131)) (node (lf 3408145) (lf 15972958318) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617434119) (lf 3490133) (lf 7674737348549831868472) (lf 2617434119)) (node (lf 1062952877763674276) (lf 9371810759746200797200) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502109321) (lf 7527172407557188288576) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 7969660049559096819724) (lf 15906676901) (lf 15906676901))) (node (node (lf 783705509597364358) (lf 783715955024183312) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 7896161310237346398232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 9933119508) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718383) (lf 8781325800401094754324) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615985504407) (lf 15033172035) (lf 100615985504407) (lf 100615985504407)) (node (lf 94905178124558540946620442) (lf 117661971955796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1777753) (lf 107762541953072) (lf 1777753) (lf 1777753)) (node (lf 16577667257) (lf 135250937036836) (lf 16577667257) (lf 16577667257))) (node (node (lf 29140078338053) (lf 1144026463994478659) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663171) (lf 7527172396562072010796) (lf 1663171) (lf 1663171)) (node (lf 6510338079) (lf 90169080578056) (lf 6510338079) (lf 6510338079)) (node (lf 3424553) (lf 1071946878650023972) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4899086345) (lf 3539291) (lf 8781623064364780814404) (lf 4899086345)) (node (lf 91277957943850287122137102) (lf 139648178307096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1053954476615417994) (lf 9371900862525073948744) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 8560027917512914272268) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389073414974177288) (lf 1144003925214478352) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 98967589650476) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 828747553654112278) (lf 16309215443) (lf 16309215443)) (node (lf 7986896979) (lf 738671711339446292) (lf 7986896979) (lf 7986896979))) (node (node (lf 1253401) (lf 954870333990141982) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 7527055295275178770462) (lf 12953559221) (lf 12953559221)) (node (lf 14564384981) (lf 891820483057057819) (lf 14564384981) (lf 14564384981)) (node (lf 15839494332) (lf 107764488110136) (lf 15839494332) (lf 15839494332))) (node (node (lf 1035927981061849222) (lf 86871082516496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 7379517380278345973806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 70925010280529) (lf 8560027915313891016712) (lf 70925010280529) (lf 70925010280529)) (node (lf 3506485) (lf 972867688056160292) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 1106053) (lf 3473719) (lf 936839987327270950) (lf 1106053)) (node (lf 7046750245) (lf 105562780467216) (lf 7046750245) (lf 7046750245)) (node (lf 5839069255) (lf 7527136368864564609070) (lf 5839069255) (lf 5839069255)) (node (lf 12987084341976450662480) (lf 7674593206973476683784) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 110511187370117) (lf 3473761) (lf 9002947965552190685254) (lf 110511187370117)) (node (lf 131404458746023) (lf 7379409281792660979736) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 9371909876321398472788) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353597059760200) (lf 972854491231944716) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 79724190736521) (lf 878288798956634136) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669463) (lf 116559775957036) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135158293) (lf 1071941933532561430) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 1062930883168043028) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945346057) (lf 878297596391964716) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548461) (lf 6715425577628246376478) (lf 1548461) (lf 1548461)) (node (lf 123709622493385) (lf 1044942876092203076) (lf 123709622493385) (lf 123709622493385)) (node (lf 115457138711704186634616894) (lf 12349079608) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 1071947979370119206) (lf 2483101701)) (node (lf 7046897673) (lf 6715389541134645952528) (lf 7046897673) (lf 7046897673)) (node (lf 44535120453641) (lf 8264961099116549947444) (lf 44535120453641) (lf 44535120453641)) (node (lf 106994141370981130044981282) (lf 7305793433487435923464) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 7822203197156533583896) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629957) (lf 10403020812) (lf 130306960629957) (lf 130306960629957)) (node (lf 59930162339885) (lf 129751902421006) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 46732801122323) (lf 13087637548) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953558553) (lf 112162266251316) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 15570526312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443416757) (lf 8707836061681529323540) (lf 16443416757) (lf 16443416757))) (node (node (lf 972861642219094152) (lf 954862087988478004) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292335) (lf 7896107270340352737310) (lf 12819292335) (lf 12819292335)) (node (lf 614427) (lf 118757658722392) (lf 614427) (lf 614427)) (node (lf 3449251) (lf 135253889826896) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3539277) (lf 972891874627551280) (lf 11074183301)) (node (lf 59926403915789) (lf 8264952072126085890064) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 9371810780636921724982) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 972852294893371400) (lf 7852630117) (lf 7852630117))) (node (node (lf 3154255887) (lf 3539327) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337380) (lf 7527136356769936703512) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879407022094) (lf 85221681004558) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15906480301) (lf 78073915899918) (lf 15906480301) (lf 15906480301))) (node (node (lf 17044108140563) (lf 13423370312) (lf 17044108140563) (lf 17044108140563)) (node (lf 864792845495992472) (lf 123158187999296) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122610110881943) (lf 91269867372582) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783927) (lf 7674737329858134196246) (lf 17114783927) (lf 17114783927))) (node (node (lf 999886538786652302) (lf 1144019869408149568) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 7822230229749414133804) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241820749) (lf 7305577260705321746440) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 6789149506826970382372) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 7674737355146901635140) (lf 13355786375)) (node (lf 1433647) (lf 86871619387416) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 8265060184905422045248) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 9395634188) (lf 7449944167) (lf 7449944167))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 95668115193886) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 828747553519894548) (lf 14027432081) (lf 14027432081)) (node (lf 16040960209) (lf 107762072190996) (lf 16040960209) (lf 16040960209))) (node (node (lf 100615985488019) (lf 17047249022) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564851) (lf 139653010145376) (lf 1564851) (lf 1564851)) (node (lf 53332287348761) (lf 118757658394672) (lf 53332287348761) (lf 53332287348761)) (node (lf 135256306680024) (lf 135251071254566) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1026919682631049378) (lf 1144030866671910996) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412128261) (lf 9371864818334892130348) (lf 46734412128261) (lf 46734412128261)) (node (lf 778271) (lf 108860778528776) (lf 778271) (lf 778271)) (node (lf 3522861) (lf 8781478931584518651940) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 7231952430489609371686) (lf 1597573)) (node (lf 3825524745) (lf 117657408552976) (lf 3825524745) (lf 3825524745)) (node (lf 1035945575462789314) (lf 9371810776238875213870) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1013431976714764496) (lf 828737101985349640) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 900799099506311300) (lf 3195235) (lf 8707836089169320017990) (lf 900799099506311300)) (node (lf 1071952929991475342) (lf 9371657641756916432920) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162573) (lf 738675560167014408) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908965) (lf 7969876222341210996748) (lf 1908965) (lf 1908965))) (node (node (lf 936828446616682632) (lf 878307490654584856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135801968320663) (lf 98967723868206) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135043605) (lf 11141341222) (lf 64327135043605) (lf 64327135043605)) (node (lf 64328208916533) (lf 7231952420594004721684) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 48932092846101) (lf 900827139401121836) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592287) (lf 8264952079822667284510) (lf 4362592287) (lf 4362592287)) (node (lf 119311307448473) (lf 972886381565771846) (lf 119311307448473) (lf 119311307448473)) (node (lf 140204243271870) (lf 127556503011396) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 1044936275599491120) (lf 4630618117)) (node (lf 11745468587) (lf 7822194185559232315408) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 9371810779537410097204) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876131) (lf 882780302345797640) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 3309943) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282405043) (lf 6715425574329711493144) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 85221546786828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639370194860736556) (lf 6125057700878335901710) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 99516071190675) (lf 12080930868) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 139650057355316) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254343) (lf 1048603) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 101165136543766) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850651272) (lf 878307492667850806) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325167) (lf 9371900839435329765406) (lf 17114325167) (lf 17114325167)) (node (lf 1810635) (lf 5534653800828964536328) (lf 1810635) (lf 1810635)) (node (lf 3383707) (lf 135254426697816) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3457359) (lf 1062968266563715120) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 7527091316375616405520) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906183) (lf 7822338321638029361206) (lf 128107668906183) (lf 128107668906183)) (node (lf 6778560549) (lf 1098953084459974664) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 878285499884830736) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573477) (lf 9371810764144247308312) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223437) (lf 936833944174329870) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 82473304375316) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 14228414548) (lf 47832447000599) (lf 47832447000599)) (node (lf 499739) (lf 117661166649416) (lf 499739) (lf 499739)) (node (lf 135804116066455) (lf 936839992360697894) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 91270471270436) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 303139) (lf 954873085252239432) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 7527091331768779194412) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 9002677715489687502856) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 8781397866791225835556) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 9076689904751377694788) (lf 11208417415)) (node (lf 61026184060967) (lf 100065759117336) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 9371900858127027437632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798663) (lf 127552744914956) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898505) (lf 900827137522073616) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633159703) (lf 109961766567966) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229187940496) (lf 1071941933398343700) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15973843176) (lf 134150351650836) (lf 15973843176) (lf 15973843176))) (node (node (lf 118209782210711) (lf 810737553727979550) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466523) (lf 7527046288075924013086) (lf 1466523) (lf 1466523)) (node (lf 48933972287513) (lf 135250333057072) (lf 48933972287513) (lf 48933972287513)) (node (lf 135255501242552) (lf 13959299120) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1368103) (lf 5829855753602429288464) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 9371909854331165917228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321375) (lf 134149546344456) (lf 15101321375) (lf 15101321375)) (node (lf 3457327) (lf 882795695508586532) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 7969876236634862157862) (lf 1597575)) (node (lf 3288637449) (lf 6420178585559972954128) (lf 3288637449) (lf 3288637449)) (node (lf 1035945575395639430) (lf 9371846805035894243374) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709823844560) (lf 972852292208689160) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1006739467) (lf 3195245) (lf 972891877311971408) (lf 1006739467)) (node (lf 3288719405) (lf 7084324427007554584600) (lf 3288719405) (lf 3288719405)) (node (lf 100344237589254090412032012) (lf 891797947497889800) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 90169483231246) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358941221000) (lf 954870333587488792) (lf 114358941221000) (lf 114358941221000)) (node (lf 9076626847213796245654) (lf 112161863598126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400518164) (lf 13153894427) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662549) (lf 7674728321559367811092) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573028832560971784) (lf 1008900885470511148) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523341879) (lf 7527091324072197799966) (lf 8523341879) (lf 8523341879)) (node (lf 14564270233) (lf 1098987171132375110) (lf 14564270233) (lf 14564270233)) (node (lf 70927023611969) (lf 114362497499206) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 78582687194285503361908741) (lf 3260743) (lf 936856480001851440) (lf 78582687194285503361908741)) (node (lf 15772016811) (lf 6715398548333900709904) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 8265060178308352278580) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990891) (lf 891787501600555016) (lf 1990891) (lf 1990891))) (node (node (lf 918813498284261508) (lf 3219847) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16308953267) (lf 7896017195049270280216) (lf 16308953267) (lf 16308953267)) (node (lf 7449747527) (lf 972854491231772684) (lf 7449747527) (lf 7449747527)) (node (lf 15906726061) (lf 747675606690611214) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136316053) (lf 12214362166) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639157) (lf 116560447045686) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 828752501791981604) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798732086116386258998) (lf 135249997512726) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1269899) (lf 918839888039215168) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 7084333445201925619756) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826971) (lf 630578723212591112) (lf 1826971) (lf 1826971)) (node (lf 3195149) (lf 135255768875116) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 7305793459875714990136) (lf 4764803079)) (node (lf 130304812884133) (lf 7527136352371890192400) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 8265105215404137693238) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 6051198665889813790732) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 711647910458277904) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 7822338305145354944536) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223377) (lf 1107970730014720014) (lf 6510223377) (lf 6510223377)) (node (lf 16040943791) (lf 7674521155976508391444) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 14362001475) (lf 100615582834835) (lf 100615582834835)) (node (lf 516123) (lf 117661435084876) (lf 516123) (lf 516123)) (node (lf 9076770979996205891734) (lf 1107976778201088038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896633) (lf 114360215797796) (lf 16577896633) (lf 16577896633))) (node (node (lf 1400995) (lf 954875276826345539) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 6510338135) (lf 7969669054559328321544) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 891802890870849572) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1677795333) (lf 3440987) (lf 9076734940747651481668) (lf 1677795333)) (node (lf 91277957943850287122169894) (lf 116558433779736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5167996939) (lf 8265060189303468556360) (lf 5167996939) (lf 5167996939)) (node (lf 15638257863) (lf 738667307924226060) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398541) (lf 963849490866397200) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104703966975552176150) (lf 123155906297886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5704933395) (lf 738675561106538518) (lf 5704933395) (lf 5704933395)) (node (lf 15839592656) (lf 738671705970737172) (lf 15839592656) (lf 15839592656))) (node (node (lf 7896026202252887867526) (lf 900827138461597726) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 6715398556030482104350) (lf 4362575925) (lf 4362575925)) (node (lf 12691792317210304249880) (lf 936849887965347896) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16376496348) (lf 16375513136) (lf 16376496348) (lf 16376496348))) (node (node (lf 819750800901554310) (lf 7084234350616960499728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713432342661) (lf 8264952088618760306734) (lf 112713432342661) (lf 112713432342661)) (node (lf 1144037465621446814) (lf 738665108900970504) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3391797) (lf 8560262117887677497380) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 936839990548758566) (lf 1335443)) (node (lf 7046733833) (lf 7526983229984559317008) (lf 7046733833) (lf 7046733833)) (node (lf 57729259987013) (lf 8265096203806836424750) (lf 57729259987013) (lf 57729259987013)) (node (lf 942183) (lf 7305739390291907379208) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 3288719377) (lf 6715398552731947221016) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082885) (lf 1071941932593037320) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 107761669537806) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 139649654702126) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406084) (lf 13959913552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007269) (lf 7969885233938512265236) (lf 2007269) (lf 2007269))) (node (node (lf 119307280507017) (lf 819754099167117364) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575607) (lf 7896071241543333707806) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 1107999867945271376) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 135253218738246) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 936857579513495600) (lf 13221568645)) (node (lf 26941055131661) (lf 8264925050528321617936) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 9371954894725486215220) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 8560262102494514708488) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828891648401540) (lf 3408255) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 7527091320773662916632) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 698140415144149006) (lf 7449665551) (lf 7449665551)) (node (lf 15906676941) (lf 891790796242944014) (lf 15906676941) (lf 15906676941))) (node (node (lf 7822230218758660702340) (lf 12885450816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288703129) (lf 109964048269376) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038939215151126) (lf 1044925283906158628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 7674674279463350894614) (lf 16577880279) (lf 16577880279))) (node (node (lf 10551960982613777399830) (lf 954870336271843392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705568816) (lf 9371729710346070769708) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 999920077649821850) (lf 6051198663690790535176) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3440913) (lf 135256305746036) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764917767) (lf 3539285) (lf 7969930289725995352120) (lf 4764917767)) (node (lf 1062944631225090188) (lf 7822338300747308433424) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 7822320312737077985344) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 82472767504396) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206245908618) (lf 783705504496336912) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424759956) (lf 9371900836136794882072) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750363153) (lf 738675560972320788) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485231) (lf 675621316556144660) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118208171548823) (lf 15033983072) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 123159530176596) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 108856349163547) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580633) (lf 11140464678) (lf 16443580633) (lf 16443580633))) (node (node (lf 88255274414894044026257412) (lf 1144026468625399884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 8265042159511796252716) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 91268592222216) (lf 778327) (lf 778327)) (node (lf 3457321) (lf 1107975676205858852) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4899151881) (lf 3318163) (lf 972885280242204740) (lf 4899151881)) (node (lf 96218744414351) (lf 6346391613663047041048) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 8265105225299742343240) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 747674507178983436) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907429028706310520840) (lf 1144021517400522768) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 101717107957911) (lf 100067101294636) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 891795194289283094) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 828743699055116308) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 963857187447791646) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 7822203200455068467230) (lf 12953559213) (lf 12953559213)) (node (lf 15101272279) (lf 891820488761327684) (lf 15101272279) (lf 15101272279)) (node (lf 134156258083004) (lf 108863999754296) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 8486322024707295297670) (lf 94567664025616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 7527091332868290822190) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106390194929471084095537232) (lf 738665114269679624) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3522869) (lf 8781695104366632828964) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 1138821) (lf 3506487) (lf 972868784883105830) (lf 1138821)) (node (lf 3825606695) (lf 109960827043856) (lf 3825606695) (lf 3825606695)) (node (lf 98531217821732469624815622) (lf 7822284274044454305838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12987084341976316444752) (lf 7969741112153366380552) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 110511187435657) (lf 3490145) (lf 9076734941847163109446) (lf 110511187435657)) (node (lf 131403384938639) (lf 7526983234382605828120) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 9371954913417183887446) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908967) (lf 1044912086343614476) (lf 1908967) (lf 1908967))) (node (node (lf 114908697059465) (lf 774708756306296856) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 117659287601196) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327403610181) (lf 82471962238998) (lf 64327403610181) (lf 64327403610181)) (node (lf 1108019665060905138) (lf 1071938082557001748) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48932092846103) (lf 819749701120606252) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564735) (lf 7084360459103108497438) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 1071964473856475204) (lf 15101272277) (lf 15101272277)) (node (lf 115457138711704186097745982) (lf 108864805060676) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 882806686598234160) (lf 4630585349)) (node (lf 10920724719606016802824) (lf 7084324422609508073488) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57730333745223) (lf 9371765743541136310324) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 7674728314962298044424) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121270329483268) (lf 3211639) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4362477585) (lf 7895990173451506008088) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132676) (lf 738667307118845964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639370194860933196) (lf 130851414065166) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 29138736029701) (lf 11678277678) (lf 29138736029701) (lf 29138736029701)) (node (lf 3825655833) (lf 116560312827956) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 15838961772) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443547861) (lf 972858891963138068) (lf 16443547861) (lf 16443547861))) (node (node (lf 972878684850667668) (lf 963869287243235380) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292319) (lf 7822338308443889827870) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608356753915930) (lf 1071984265065775208) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3482023) (lf 13959692368) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 1044949469739221040) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 9371756716550672252944) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514274869385) (lf 7527172402059630149686) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 1044909888931430408) (lf 7315693637) (lf 7315693637))) (node (node (lf 2080497675) (lf 3211649) (lf 2080497675) (lf 2080497675)) (node (lf 93091568025198314593337364) (lf 7822284261949826400280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879004368910) (lf 828747553117241358) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15906676941) (lf 8781478919489890746382) (lf 15906676941) (lf 15906676941))) (node (node (lf 17044108140551) (lf 13691543628) (lf 17044108140551) (lf 17044108140551)) (node (lf 516157) (lf 139650862661696) (lf 516157) (lf 516157)) (node (lf 135804250415255) (lf 828753601303609382) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 8560181045397803286550) (lf 16577781975) (lf 16577781975))) (node (node (lf 999903581552459926) (lf 1144019866924638272) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953567420) (lf 8264952087519248678956) (lf 12953567420) (lf 12953567420)) (node (lf 15101305045) (lf 7674512142180183867400) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 7305658340891777351716) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 7969885260326791331908) (lf 10134610055)) (node (lf 26941189349415) (lf 94568200896536) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769540) (lf 9371864829330008408128) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986815079) (lf 101164465455116) (lf 7986815079) (lf 7986815079))) (node (node (lf 26939175854093) (lf 878307490117713936) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772796967) (lf 98966650126366) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 891797948303196180) (lf 15101206729) (lf 15101206729)) (node (lf 16040927441) (lf 108861583835156) (lf 16040927441) (lf 16040927441))) (node (node (lf 118208171532435) (lf 774708756708950046) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 6420241643651337650206) (lf 1564843) (lf 1564843)) (node (lf 48934106505241) (lf 127553751547952) (lf 48934106505241) (lf 48934106505241)) (node (lf 135256306679992) (lf 12348489776) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1026915284114751620) (lf 1008923977362178134) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943860034904130) (lf 8265096202707324796972) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8523603999) (lf 114358336749576) (lf 8523603999) (lf 8523603999)) (node (lf 3359023) (lf 7305793448880598712356) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 7969822193439333613606) (lf 1138823)) (node (lf 7046897703) (lf 123154966773776) (lf 7046897703) (lf 7046897703)) (node (lf 963880284776317062) (lf 7527172397661583638574) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123709958095064) (lf 882780298319101960) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 900803497552822404) (lf 3309923) (lf 972886379753832518) (lf 900803497552822404)) (node (lf 1071961176664260750) (lf 6420241640352802766872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59929625468997) (lf 747682759421771784) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638241481) (lf 8560262104693537964044) (lf 15638241481) (lf 15638241481))) (node (node (lf 936828446616682632) (lf 900827138058944536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010591510958326464662) (lf 100067235512366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 1269808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1675403390463279156) (lf 7674674278363839266836) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 48932092846089) (lf 918841537910636588) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523358271) (lf 9371756724247253647390) (lf 8523358271) (lf 8523358271)) (node (lf 14564368537) (lf 972886379418288198) (lf 14564368537) (lf 14564368537)) (node (lf 140204243140798) (lf 134153572876356) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 1062950674377408560) (lf 2483200005)) (node (lf 11611234443) (lf 8264916043329066860560) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 7527172400960118521908) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 7674737322161552801800) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787525) (lf 3342711) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170899) (lf 7084360455804573614104) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 882790748511567884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639370194458083372) (lf 738668407435853838) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 117108257235091) (lf 12080144436) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 105565330604086) (lf 4362543129) (lf 4362543129)) (node (lf 48934106488855) (lf 1269888) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975260759) (lf 108861718052886) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 253979) (lf 963877534855512118) (lf 253979) (lf 253979)) (node (lf 17114325151) (lf 8265105202209998159902) (lf 17114325151) (lf 17114325151)) (node (lf 1810587) (lf 76974940848136) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 14496563288) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 118755846455344) (lf 1006706695)) (node (lf 95119232770189) (lf 7822239221555506102288) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 7896125297933001785398) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906709733) (lf 78074720927756) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387271) (lf 10939924496) (lf 96216999387271) (lf 96216999387271)) (node (lf 103916265447589) (lf 7527172385566955733016) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448785) (lf 972862741193359374) (lf 5436448785) (lf 5436448785)) (node (lf 8523735147) (lf 6051207677487115059220) (lf 8523735147) (lf 8523735147))) (node (node (lf 47832447049751) (lf 14227767363) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007677) (lf 123158724870216) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571270) (lf 972868789379727398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372058511608756486326) (lf 11006246948) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 319523) (lf 963880284506996808) (lf 319523) (lf 319523)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 1810645) (lf 82472499068936) (lf 1810645) (lf 1810645)) (node (lf 3408159) (lf 747687706687225892) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3342681) (lf 891820486949388356) (lf 13355901063)) (node (lf 61026184060943) (lf 105563317338136) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769480) (lf 8265105220901695832128) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 129751768203276) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398543) (lf 918813493921603600) (lf 44533509398543) (lf 44533509398543)) (node (lf 93694038668630720082395158) (lf 112160789856286) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 10066550806) (lf 1728595) (lf 1728595)) (node (lf 130857723298000) (lf 135249863294996) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 6715326495144419672198) (lf 878300893987373086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1400987) (lf 7822194193255813709854) (lf 1400987) (lf 1400987)) (node (lf 53332287234073) (lf 10402922544) (lf 53332287234073) (lf 53332287234073)) (node (lf 134155989614776) (lf 14496235568) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3691372583) (lf 6346364587667236257808) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115943859833552900) (lf 7084360467899201519662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114587351) (lf 135249057988616) (lf 17114587351) (lf 17114587351)) (node (lf 3506479) (lf 7969885242734605287460) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 882796795020214310) (lf 1204363)) (node (lf 7046832165) (lf 6641539514444890226704) (lf 7046832165) (lf 7046832165)) (node (lf 1646665) (lf 7822338317239982850094) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 1044909887320358920) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3244397) (lf 9076843033735778336848) (lf 9597722763)) (node (lf 35737416622125) (lf 7527046284777389129752) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827885064449117683724) (lf 936833943771676680) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 91268994875406) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 963877532842246168) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 116559910174766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319301) (lf 13154607172) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662517) (lf 7969876226739257507860) (lf 16443662517) (lf 16443662517))) (node (node (lf 84122774184073) (lf 1144008874291871788) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228243487) (lf 8264961087021922041886) (lf 4228243487) (lf 4228243487)) (node (lf 8265118743802991411352) (lf 1107994370387132486) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 211114890608704) (lf 118760544075846) (lf 211114890608704) (lf 211114890608704)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 972885277557686320) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 7084333429808762830864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 9371864822732938641460) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 7969930263337716285448) (lf 1925315) (lf 1925315))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308920467) (lf 8264952076524132401176) (lf 16308920467) (lf 16308920467)) (node (lf 5436399631) (lf 972854493581082636) (lf 5436399631) (lf 5436399631)) (node (lf 15906726093) (lf 747675612059320334) (lf 15906726093) (lf 15906726093))) (node (node (lf 810731505810817156) (lf 13087719478) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288719513) (lf 117659958689846) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426780905495) (lf 882795697320525860) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 10067378198) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1302559) (lf 918841539252813888) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268288241712) (lf 7822203208151649861676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1728715) (lf 78074452492296) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 15838740588) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 7674728341350577111096) (lf 1543626759)) (node (lf 130303739076749) (lf 7822284257551779889168) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 9371909859828724056118) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 666609713886167052) (lf 16443613413) (lf 16443613413))) (node (node (lf 6420178585566483398790) (lf 878288798419763216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460757) (lf 7896125281440327368728) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395977) (lf 9932333076) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 8559964871516177481748) (lf 17114718439) (lf 17114718439))) (node (node (lf 118207768879251) (lf 14362894422) (lf 118207768879251) (lf 118207768879251)) (node (lf 1007679) (lf 123158993305676) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061472918) (lf 91269868027942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577798361) (lf 127554355527716) (lf 16577798361) (lf 16577798361))) (node (node (lf 1466531) (lf 954875284275494988) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 8559964864919107715080) (lf 794719) (lf 794719)) (node (lf 3522847) (lf 972867685371478052) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1677860873) (lf 3473755) (lf 936856483223175236) (lf 1677860873)) (node (lf 91277957880799342247591950) (lf 117657945423896) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772262603) (lf 9371864833728054919240) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 6789140486433576091660) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398537) (lf 963877532305375248) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 139648580960286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430150867) (lf 747682760361295894) (lf 14430150867) (lf 14430150867)) (node (lf 1990771) (lf 6789140490831622602772) (lf 1990771) (lf 1990771))) (node (node (lf 7896026205551489900678) (lf 918821190502998046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575917) (lf 7084333437505344225310) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509781) (lf 1071957876786708536) (lf 123709622509781) (lf 123709622509781)) (node (lf 16376496316) (lf 16509747248) (lf 16376496316) (lf 16376496316))) (node (node (lf 1035927981531652258) (lf 7526956208386795044880) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377247941) (lf 9371756733043346669614) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 6789140484234552836104) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 8707836070477622345764) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 8560262118987189125158) (lf 1597587)) (node (lf 3825606665) (lf 7822131135164449013776) (lf 3825606665) (lf 3825606665)) (node (lf 40136939708425) (lf 9371900848231422787630) (lf 40136939708425) (lf 40136939708425)) (node (lf 843843) (lf 7674674271766769500168) (lf 843843) (lf 843843))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 35737416622097) (lf 7084333434206809341976) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886871749) (lf 1107970729612066824) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458493610) (lf 108861181181966) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14161207443) (lf 13087522846) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 100067638165556) (lf 3825655861) (lf 3825655861)) (node (lf 8117540287063797563540) (lf 14496235547) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007253) (lf 8560181044298291658772) (lf 2007253) (lf 2007253))) (node (node (lf 101715094446217) (lf 864790095440904244) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 9371810767442782191646) (lf 12953575599) (lf 12953575599)) (node (lf 778267) (lf 114357799878683) (lf 778267) (lf 778267)) (node (lf 3285391) (lf 13288603718) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 972886377069330480) (lf 10000375941)) (node (lf 26941055082509) (lf 9371729694952907980816) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 7379562420672666271798) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 8707836055084459556872) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 7822239225953552613400) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054918) (lf 10403037198) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15906676909) (lf 936826793187737614) (lf 15906676909) (lf 15906676909))) (node (node (lf 954862087049461892) (lf 13087801408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 112163071557696) (lf 12953526453) (lf 12953526453)) (node (lf 103367511432038939215052822) (lf 1071946881670430756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 7305793441184017317910) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399822) (lf 963877535526600768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806492703664571351088) (lf 6715425585324827770924) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1810525) (lf 666607514862911496) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 16375611508) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 8560226100085774745656) (lf 9597689991)) (node (lf 1062952877763674252) (lf 9371864802941729341456) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668971721) (lf 9371846814931498893376) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 675616913140924428) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206245908614) (lf 878297594512916496) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002839869819446395028) (lf 8265105198911463276568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432137) (lf 747682760227078164) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452463) (lf 90169885884436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615582834823) (lf 17046683683) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548467) (lf 139652204838996) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 108862053597232) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443580601) (lf 101166210285606) (lf 16443580601) (lf 16443580601))) (node (node (lf 125906229502117) (lf 963886881576763476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 9371846803936382615596) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 9127198728) (lf 8523604055) (lf 8523604055)) (node (lf 3391789) (lf 90168543805476) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79791760533807327459983364) (lf 3375457) (lf 9076843027138708570180) (lf 79791760533807327459983364)) (node (lf 131403384971431) (lf 6420178589958019465240) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921925) (lf 9371954905720602493000) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 828739301008605196) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090457605750796) (lf 10939990040) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015777091751) (lf 105564659515436) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309182611) (lf 891797948437413910) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 882786895388868628) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301653) (lf 963877533244899358) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581245) (lf 7895990176750040891422) (lf 1581245) (lf 1581245)) (node (lf 14564384969) (lf 891820486613844036) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 118759604551736) (lf 2089087) (lf 2089087))) (node (node (lf 3288653861) (lf 95667175669776) (lf 3288653861) (lf 3288653861)) (node (lf 8412670170696942895236) (lf 7896026214343152943150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 747672308155727880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 1044925282094219300) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p29093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ca2bad14321ba15d243cc06521d509fe2d3835b04fe21e28a2c03122ed430e03288138cf643ca142c3a5218509fe444881283f7018c0e991450cfa09fc14281fa912711e425641fb83f60bee17d8370905b224c41651a382ea005c06d51178bb2445a8d0c089000e036a8cfc79b10650c0e0e983030d0207da457c1d3115d4676287919b9102215645b8854a2ef0f3c3219176a3330f448cc46ff8dfe16f408f85008c2b01c487443ed879e0fb2186c06d03a60c3430a51998a5e101a8c3c53910c7169c43188b110e922be3409186911b067c8cc47c78b9a1482208c67502a30f640328410800319ac34a8737114e22bc45a8815111a1f1c312800102a1225645a8894a323090c3238491232106860d091998072023a8cbc5eb0c21202e45d880b06b546561d183c6a3270f6433a84510821437e0e990de91671d2c18a4527832e023a291c5230b56149a437c1170a1205442b887c7102a21ba456c74b0aa90ffe1eb83fe904b0e74187835f07811f160188509022e0fb40a8882511661f1241bc837115a1cda413c8270a1222d44358574a3231a54355518f8c6218cc010518d8e7618f28c5c8b5111a1892456c87d115946260e981faa30f0c0c0fd4739846a0dc239ac7390c3a1cd28c2c0272285460e33b910ea3030f44336852d080d45fe1d7917d8be6071a449c8930d0945ee2d984a68a8b18d437045438a8a150c2de489390fa224a8a1c3cf0c92141c1f6455787b2111c8a145558aaa16c42ab47cd80e21f328bcc4f70aa545de28483ec81bf0f5c06f51758cda14dc2034317833a01840474315862a0d9418b51738f1e1b828b8c00502e110361ec840ca2df119404842e380d6104216fc2e306be0b7a86fc07121bd45b60ae85f10aa51cce3128733111a22d4453516b8b52063e1d4878e82ef05dc771818b1efd05de0c4818f1dd505ce0bb801102e544363a2910c9bdb36ec6f682c11bb545a60e8804103c5459e1c685db224d061e0c38eeb1efe05fc7984187a2ce3b8c0c38ecca2cf06340c08f2ca2cb046409b516389ce164430947e590461f928b0c22b04f107ae33081eaa2bf025c05941fd874e0eac0fe515d874a0c3a8adc11902e142ce13c8771216545660508b56a19f06c486785bca2af074c30ac68103f9184e30a85a90c2545561799153917e200e4588802a2a3096c131822f0169453e0da80b4a29b13e438348a1916a22828a5c39f07812296009863c913b2274452514983a619f431e5147823e150c28051458cfa018c0fc4831906222cc3d748579162215a8a1c03d07fd1c0e31e87030b790ede1c583b687d70f3c1f55141916620c289fd13f22823d8c0ff8f56a283085c1058f4ca27f3d3c7b882051eb944f6030808a8dff1bfc2de40ef81de03d40738ea081df393c0778e68a2771cac3bc5139823204e289bc4730b86125289ac15d0be2072a05ec5f3075e1e4205cc0b9000e02f2899c4db01fd42de1d390b6a24f449c30051318bde1d343c7512f835e0e4c0a481bca25b06bc1cb80c9037d44ae34884df0de91c9e1d1873b0f1d1c6639387190c7944a63019127877644964438889103d071e0d881c6893717ac88f4497892e167424d51238b8215a42fe51218b9e1c7c3be511f87461e4288ec53d22371e943e843cb8ba21dea0a0c7790ef61bf432b863c827704ec00481408793074401d865f05a607a2049c3cb06ba0f22048c093000a02423cec04707f51e6e001879d0f3510560378414a2331cec3c785b10e0d445e3018787222b22e443f511391061f2e45887ca882b0f642a6867f0829444632983f8a21f074c18081faa21b0ea43c6510b856a0dc2884c7250ed521b61c1838503d51e7e3cf886d0ae1441e1eb81d100920082882c659094a0fe2881c44521f9334e66985bca203198402483fca1ff21f441650fd8cea43ca87dc89d10d9103e1ec840ea1e70f6420847cd87b243ca3d5c7d70c061eac445413382661f3287cc6cd051d43de26090b18f4e1f4a426d0b1109943d60fe867d0d021e4a879c683082143c60e981fc908f211c099c8bb10fd04be0978133004143be116828ea1db173428f50eb87b21052874c3d90d061052873c1d30d0607f2455c8290f6f22ac3db50e586fe0f1a871c8bb108d225e45588968ffb1eac3fe48c991562322870c8b5104d437e34181fa90bf22ec42f47a78f4e21323efc8b70fbd1eb63d688470989219e44488668f4b1e9443150dd904e22d443550db836206d406c509f867a427a86cc34905e5435e18c836b052543560ea81d706e1434e116825ea1a30e14365877ca1770e2485d47c18f4e1efc07f47a98f521f02867c11f038d433616390cb90321fd645b87f4a1930f6c1ee85bca18f13c429e50c587b219ec0378410a1870ab4860c22d07020dc285fc27906b20bca85ec1ef1eb942ee15582f2a17304d40d650b78362056c0e340df8cba0ffa06ec0dd001e037a85ac8c5076e20863d588208fe31eac3f850b3a15a1e1a858c89f118142be13c90ad91821fb644f87ec8fcf22ec3f350ab823200820e4c1b1039142a627b8520a14f205c852c8bb0f99428e46187d591121f5245cc8bb117142862ce84c2a13f0dec1e0460787760efe45c88bb102d0ef62eb8602868f0efc1a383bc8c0b06bc2ed838d0379166630385990c09427619283890779426e34f836f0b79) (ReplayFast.packedGroup 6 0x12b292fc65907fd49761c285cb0ef1496e2398492a4b317ac307525790061f4292ac5cb2471494e33e81f6a4a301a4147524f91721e1a42ec20320110b2642e87fd059148d62f29234a49b0e8c2f583c50eaa1e3a925c37d2429492627b8550a48f07bc178524589d6184a921c5cb2431490623984c2a47f04d416e523d80d2008291dc343012548e6361877aa40f044408a825900be481a91bc6c50162097a91ac0c9038142c685884c28f470aac0f787a30fda09d2919c39d06720f12918c37f2429483e1d5920ea45f428c0df522d8cfe1032915c0c90bca1dc436884c3109221443d3880d0fae23040e085350f1148a62f184731099489e3688786a44b17940a7840521ee0702426c787109a130a911c0c909854886170836b04b5487e1b3825aa43b0cfc049483d90be20f290dc7210ef148662f4857d0c1d485e38f8778a42b0e7c1e352138bc61014398855f09e214e2908c7310f0915de2f48576a3ab4754249520d8b0e4832907c0d1117548362e3860e8aef15dc307520b81a20a3a904c7f110a1481e01d808ea40b219c46152038e5a1e12900c65f03c947fe23d85bca3fb0c040e351fb8a4243d628e804721e947e619c8092a3ef01140f151f582861cb418951f38caa07928f8c06f081d0f061ce83c0a26702840608299037e44cc8f7c7bf0fa5456e0cb915aa3db27c406489eca3d719548f4c03b03cd22262288888a157019c85551e784f21fb43d143ed8a1a0fb2458c0691161479602081e690f7198443d51d3808a474a8f1c00503d11c061b887010571478633080490509443e036910ea30f17542789186a3bf218429c51dd80860fea8edc6610092100211bc69d046d21ee02483fe8ca7194c22a887aa3b301248dc487b808621ea8ebc49923ab210440851d38caa0b4616881e8a20701c488151d180de43f28e5c6752395469632691a4a39f11dc34f51cd855a0c4a8e5c44905c520c634181f8859f20c403f4253859e094a89ec19d2279215e42b8870a393197c0f451c7855a0e9418951c58b52154a8e1c38121a5470605884aa82af055c09051bf80c2066c04751bd8076018c8dc51bb8caa079a129c25303c546e633b8655050b46240fc81e9050a079a8dbc66103d13fc633081e6906b3fc4297879f8f3e20d28ccc117012a00a48cc519f80c2066c044519987a2467c7f851378076078a874c06508a20232400c03d08ba0232258c80105e512ae25585ad0961190e08c864322b522c614388b09fe301748cc43c1866e0f025d2cba51d293f363008fc7901a22027a9c68103f1312615a914c974b2e94624451b8a361002624cf531892018c8744c499d2a2e9462448ab8c8e02540168243014a22ac1f54c499eaa31247e380651f99312689b91b71eaa3fc403284b9189243ac105867b1fb546de2288f528ae746042968572904f172c3ba463f8c7e1a1217ec2fd02e90b5616a851c9047209c411411b82360c628dac3af1ffb17cc0e44fcd897243ac33d8fcc989312e4875867b1ff92e9625b8f5487db19241f64b9397262e940a48c48972705340a58b92a3670d7418c4573906a43ec2b951b180c6023245ac8b51fc63f141058fd0a26f44dc74a51af8bda071289bd1ad226e3d528d6c065081d22260328888a35717cc0e551a99a7216f286bc3a521ad469624383ea9fe33fc47e3820b1fa93fae74a80e91cc13f9e7f58ff1085e3f9a8bac67b082545163b786fd0ed944de25b8f529fd7108c20c8fea85af0b5c28e50f58cb20ff285dc3a5062122ee2f681c8916f16c429048b5916a3f641038fca916b083c1108fc2916319f40fc489f913e3fbc20c8fe8913f10b42108fe6911f1a0c20948898cea104a3e2c1810f891bfe86486fe90df0604437488780be43ca43ec1d321e921ee1eb91a490ef0f448ba4875899a44da0dcc1af037106fe0d781be83bb07340ee43e7879e0f9a1f4c3cf07d10fbe1e783ee90e70c7485d41c1835e07020dec1af037906ee0d781ba880f0f4420347898ee21e223c2c7710f091e0e3b887828f0f1dc43c3482388664512404c82310111f5e41187d68f87208c3e1485b9112221a427c88910b5210e444884e902b222442147b3902a1eca001c87d00051ee643e87b89083227c420483b913e20ea3eec89f0fb91efe44f87be907322c441c47f791621fda3edc8b10fb5203645b880c8f4322dc3d04035916e00d241fc8b7107d203e45d880e8fff22ec3ff47b5916a1ed2312c88f0c49169e43d85a690e321d42d3481190ee169a407c8710b4d203643985a686b7203c1ad47a390220d6a3d0c80d06b500d63d1803480071e8400151a78cf610328b7c1a322dd0b8e1ec82e283fb074c0fe41eb83a207aa8a3c3dd228d44d60d89134a25b1794896479d87ae1e72436c1d110d944161eb9104a2230f5c88841218366048211bc1d5046d07e60e981f883ef074c0fb447b87b611ea0f4c1d103d107960e881e483cf07440f341f583a607d21fdc3d707f510061eb840088270f6420942b983ae0ae2280c3dd0a01078e0e881e2838b06c40e241cb8362072a0e1c1b103850ff61eb83fc87f30f5c1fc518380da460a898c3a92261439e03890e6a2030f5c88050d18ba243428d2c4a307f945de1b583670621450e010863103f120b60a980208c87032c01042638c8620b48a2425d84ba0d8413150dd888e)) (q (ReplayFast.packedGroup 6 0x12f46664025a602008c64b93091b1200946878cb325f211ac02a81b3036a085410f8f551aea441c8e99183115e36046748d011b3a107c16740238c2e008c68792f926024c2423592d9014e014c2438cb1050e009a053c6171a1e4c0497c930908d64b642dd81b30b6a16bc2dc81b5220e1b8c05384b5042a34fa013c3e9196100960d981b5004a441c01340238046185e9848c9507d612d464e43eb9a1e4b6497c930126121b8c23540239a1e4c242dd81b30b6a16bc2dc81b5004610942188d7d220e029e10a91a88047343c98092f9261211ac01180a719610fa625a8cba850f12dc9738ca2814f4b6425a93028047343c10a802280a735f437183ea8047343c98092f9261211ac96c85bb0b6a16bc2dc8023235212d4143402380a6343c9808cb325f24c2423580a70046082410f8d4b1ae6460c8e98cff261e339a053d30100a6008c6878cb307d2029c41944079b0e101c66443e9a602014c6878cb325f24c2423592d9043e0fa2203c8b11a910fa61f48407096a12dc37185bb06de16d41b485af0b7206d40d8828b19a5101e01191830dc612d465c930f1a090fae25a8d8687d3015401182091a8e1ed43d8807f07d220a43db87ae87d305ec0da81b3220e35c40d883eb07d2185c281840725ee14a4672817102fa33ea3dac7b50f5f029466388b1096a35da029c0231a1e4c0496c92f9261211ac3278239047e014c3d887af21c245046768d310dc606d40d9910725ae011469a84b51ae635f467392cd07da365269acd87197235dc1f692cd1b5134c62dd85b50b5e16e48d48d3500aa323c8c188af19ea21dc6a04ced843e343a143c6e31a7d014e687930125f24c24235828700aa014c0288d4b19fe460c64dc21f1ae50a1e687823f00464c0465992f9261211ac03f8209043e0a1c6a58d391ae6460c8e98cff02fa339a143cd0f05420a5410f8209047e06cc0da84b5096e326c8838d311a7e4b841438cc09937343c11f92f926024c2423592d90b7616bc25486e3193632e669f8d7723a633b264dc36f06c60da40be8b15167e1b8c1e1828b23063412235ccb9193636646c89313084a16ec0d985af036a085469e9107095211ac5a45313836606d42438d85220e4c4610a8d3ca61f01440be807f0f62029e3da80a6a6134be49848d24a61b1c4c3bc530b8e261c1a984c69121f94c1e3ac8552a60b193c1b685b90d2e18f43af87590e0d4c0e3718cba97b735346a48d31090e08fc5ed5301a5f24bac692451988a61462657cd531a9612f466140278046009c657479f8a121e7a97fc215043e34d297ed2fd0852107c6c152fd9afa10d46c64025804a008c65452fb91ee157447945198a320fe297ccd0f0446322a659c0f701e232ca8b2c04722c9101e02a8406a5ef06cc0228138a5eb1a5c8a452f3840a34ca6adc3d707b211b2489c55b036616bc2dc81b51ab60b54670851f0a12060448a891300410b560d985af0b7204e416a8136a5e3196497742cf90ee05f416752ef89420ff2976cd6507b2357c1eb8d5b0b6a16bc2dc875f0eb235ac28e8d6d0a9e141c29689dea31f06cc0da918ea5d34ba46af52eb8dd24b62974cd63096e3312052c09501ce0292973c1b5036203841438209195522ae24888aaa5cb226c87f83eaa5c7176c95552e1991a323c11181f90cee34f2669c0e119a54b7e33b81f8a5bb4b74137826b1aa54b762dd85b50b5e16e4661826d19a54b6e0da81b101c14b5e0d981b525ad4b661b185af0ef54b5e0f381d10c56008296ac38d07714b4e968845d191f4b4c0ff8215191d4b4e698820919194b469688217041634c2968cd3d03fe35428c0c14b037544ee2e7838322751e7e296879f23014b3e341807123c14b3616981e4a5971b6487952c98d661af431e52c78cb2195c28e52c58be21d2c0b68552a587200c40d43f583aa074c144416b89be0fd4238416782ce05ac01052c18b861262394c6bb0d6218f238dc71b0e5218f295fc2a300ee040a958c22b018a4ac295ec3a70be205b40e352bb8baa176463852b9874e056c0e152b78be205740e252b58f4e2192959c5f102ba071a958c29907321b4485952af874e05a40e144af8d8212ba3e1c7c311154ab6151807b02054aae0df824d82661802125c24d0696092a954c5d90bb62e7a71cd0731c72107c84152a78afa4912289c4f10ac2144a952c5870c2511fe2d0847f0a214a8e1d682918e8617bc3c7428d85220d9c14652a18d82129a94fc4f1101d4a6e36d929aa53b45dc145529b875a1e4294cc8bf0f094a5e2e5877aa15f1b448578788a52b1a040fb524d86fe172c9268778a52700e404643c186fe0f021e2c34307894a461bf877aa50b179c1cd873125094a3e03481f4a51b0e6c2f38786a5171fdc162528987460f12904c2792412130a943c39f213d08ee11d82c2a50b053c3c490a3038143e605f90f8a50749ec13c5281867e0f1293fc65b03c949f63a2878ea4f71f543f745778b8e15da427c35905891fee36083ca8fe70b1c3f987fb1016213c2d18512a32b0dfc8ca52798b9e0dfc90b52779042211293ac6db221912662398498a4e7164c30952718bd21842937c4eb0c2149b60f8915ca4d71afc35ac6b50c7949a61c78784a4cf138c8ff52659186216c26685fc815b11cc40740a9815a02a292ac38524a9498e2c99244815302a401052618b66) (ReplayFast.packedGroup 6 0x325c3068c9d0bf61e0464341b5804a04342da85b9036a34cc97f918319ea1d8c3ac85531a7635042988d3b1a8616d42d786e90d223d54306843b0bf631f20dac219042a35640e781b506de0da41819251115d06d61b485b5039e1e446b78d69230633e40e6867703a6193c1b685b91ada32ac3af866b0f02357c2ac8d6b0e0e0f4429b86f90c9606d20e7c67703a64c143b192ec836b1ccc4f486930c7904366478d451a66080c64840a7807e0432042c1970111009e32d825703cd00960138d0d00c600946878023050e029a013c0251a26081c68740258b6a16e4013817b033e068c0cd8271004a074c45783eb0aa6073c042888f07d233c468d8d2119b2345c695805d0f3d02160e983eb0336068c0cf81b3036a105c042918f004246241ec82e519e2346c66c805d1a2e3484297886e839f19dc029c33b23110096013819b034616d42dc8053004a4c1c444402584e2014c1ec8025039d014e138805321b604140114053804e221c0cd85b50b72068c2a8836f06d20db43ac83190dc60a240294271804e066c0d1805f00c6019444385b50b7215441b7836906da16ec3ac82930632014e0298caf059e332c6cb8d931b1a09c4176853117fd0b3e1b485b50f2634a425e8ccf19aa14bc1768bff0da2315a029ccbd059e33fa013c02700a6017c031806500c233dc67c8cbd19fe082c16a4053804e06cc0d88023006e023c8c782870cd233c40b8816f060a014a334c1cf221e33d467c82171a050a1e12b828685ab340c2dd82cf897a3412029c5b50b721144232854e804f009c00280370045013639082e0804f014c0268669004e017c0318065039e0b3c3b181430b6a16e42a882d5198207fc5d242cf8b76019402f8cac804f19a4029804d028616d42dc808f0112009c08282cf039e1144232855105aa33045d281ff12263592167d18f02860dbc0d985b506d216e40da81d3115e07e4010828f07b215645d292e9042e1b8c167466980a601344eb808f07d6074c33449d7828616d42dc805f00c601940e785bb0eb215645d28cad03fe35344eb8cc2995b358c4eb8cc4839f4b440e7466988ba4b4c0e7cd6725e63512029c04d0cb6079c12b802300be0da41b78063051211ac0e786690b76014c96e808113fd19a60118063110d073e011805f00ca4ba2029c36f06c6481c048404d809a042401180630dd2221a026c053028616d42d785b90122022420b846108c6112c026805f00c6154416a851f1982332432d81e704ae073c6c28ceb1b2232ec6d141cf839e19a41058cc5195a35946af919919c133262dc85af0a3e16d40a18551199233346698cbb1a7608146d14cd39b22081469c4ccd9a6e08146c24cc999d6081466e4cc18b7216bc28f85b5028615446a78d4b1a92337c65dc52f0a12060456d45198cba146265cc36f06c606d405a80b90082096a659c109006e0232658c1b3036a074c0388020804b06cc0da80249957460c33b85b50b7201c445790f321d611342a94ca98bce06fa651cd6f0412355a64acd690412354a62fd0a70771305627480dc906301c44184bdb90320ed24ebc4b9096e364a167ccd1059e3662443cd0f1a4a082c6864833906635141118d50906708241088d668f6b305462f829b1a8a07bc62547af8ec21de230bc21f1a8d16ee00980150ce24c12254c7430a9d11ae0118d0f194a039c0788cbf00be322a203c9b3054a26321f4c40707d210742198d8c880f35f46c284271b050fa62038d9080a7196401e845725dd008e0298d0f004607440e992d08047008c254803b07d211ac68744a987d2008c68781b3036a00841108217041616ec044862b095116ee1f48d0f036a06cc010862b004e008c274820b042e088404784a9a31e34246868d1303d20ccc8c444078836368a1f4cd2500a74bac013d2d900a60fa401386e31b31009e011802707d2014c33e8d0f25b24624203865b007607a411083351ae9101e1f48d0f042e3d521f4c617004e014c366802303a60fac0f683e91afa12dc20343e9836a06cc01381d307d2008468780531162329407a85bb0b5e008c1f584a9090e044447843e98c2e343c1f480270046014c458803b042e330425b8d388c2f343c1f480270046074c0d981b507b2008401d846b842e34221f4d2d9004e16ec2d7802303a60fac25480530dc622c46878ca506de06cc1b181b51b0a121c1f483d9004200ec12c8d3d047e2c0a1f4ccd1059f12dc6c8405380a61bca143c03b25ad014e1b78369004e19dc01181f9051e014c68e8d1b096a34a2053cd090426344a029c451110d009e02980271a1e4b64053836906de0a244938d0f059e009c01183eb050e105c96885bb0b6a16bc2dc90fd07d10fae0d981b507ae00f401042879a1e0a1c1b782cf06c6009c12c80230b7616d42d785b909524b441f5845107d30fa46a543eba5a216ec2da85af0b7243f45ed83e983fe46a2143c027050e343a167c0531a3a12dc65f4287995607fc654405386de009c96c8d0f06d24b6c029828a814f4b74029c6e325a1009e68e81b50366441c2dd85af09520744011803b0042009c6878ca5036a06cc0e8803b0042441c68b85af0b72121c20c89cb1a1a082c1038d251a2611948e9851f1a42336428489d6804f0f6468d402583a200ec010402386de0da40da81b126024c240118d8907d6366c012828b01c2))) (q (q (ReplayFast.packedGroup 6 0x19c0e44eb9806e02226c0cd811c15391e340806903f135062f0839b13ae053c6a04db99b7208641068f4c9b7337741008dda9b5336a4107820d1bd536a67b182251bb9369e02f91a09b47404c70582191f9d367603081749b37494c94a878c9b33018c8c447c98ffe1f226cbc7450b7136561d590c09b2715848634d918fce1ffc13a878105e136363a5816d062536260a482f29b0f179c8974d85800a07d26c1d29521ce07d403685549b0337f41028e469afb0e2419283b885eb053439882f490fb17cc1d7887c9af322c41884d778be602f42dc81c703921b343968143017e42fa6bac74d0f2535ce1c18721094a33e635d8cf89ae31a8425246af87061fea356c3771611186635786190d590d2e1a583b49adf1acc8e741358e4a04d416f4d6d8cf21d3a6b5c69108dd35a636184a49acf1b1412e4369817a1b4c1b44d65998a358e06187c09abf13649564d59a19205026abc6c70ef935560618e4e9aa7340c1da4d51817e09ca661c6cd0e5a330a6a7c5e3244d3536021851e9a9733044624d4989b20f8424b4d478f7e20741da4d45902e42946624d43871a33126a0d0a3037934fe63e91f5037934f61d5913499eb075c67a4d3ba51a43e46544d398b52498269bc23106e133762f38cdc99ef1a4467b482d82b220b269ac05f011934ce39182de8f831f043e945419a6210142d085409a63134c20284c09a4f0e5c0df42f984e60d6417c4cff81aa33fa692ceb9251e4002690c0bf060934760f78b1a9a2f210c40f4d1380da07e2687c5f3216d343685383ba9a130fc42554d058d2e096a43ec87d00d23ff2681c8171a0342948964ccd83de0c8c8004adf8b721d146664a8b95be053c5454cff81a6008262ac1c7219e05d25cbcac118aa052c5cb4cfb85621c1a67cc2db05ba01140f34cf78b2a1daa67ac2af004133c68968397250533ae1458ceb051d33b61c68389172d2eee14f82a5177533ae034918899d31a443764ce789223aea077c0ef1cca3db40748e9899cb1a443794ce181e6399266fc3d707b2119a66ec0c1037d328e65182e099ab08c431e4cd398be44ba668c1c70392019c06d4ccfa14e0ed2666c5f3075e16e40e381c90e86019c8d14ccb802e05d243cc47110f2119a664c06303e9331e1f884a6998b030c2f281be998717cc1d787928dbf1b7c31e4499899e1262660c821077132f605f81c89977205c1da4cb1874e0dc2657c14f0bc206f2656c1350a4532ae197834699470dac13047498e7e1d2431e4ca1845a096a64fc0a1257d1b5636a86d90c7932761c9922499370e5c89948238ee2445a138c46304e111fe2ce847e8b7710cc41141fd8baa16ea038c07103f90f161bf83c4993313349604c978bc64ac2455c5e1230112be07388aa85fb1744257402b8056469208ec11d05f931f62f38c7c93af0e544eb44a58706129264ac65f2599324e1bf9288992310d48c243ed80620fb2647c06122b5094e020825290ef017443b48bb874222ea167c65d059d32361ec8cb0991701247f84c8986fe4a5a447c071111d07ae02481ea990f0e84959484f909e091a63ec39b0f092e9609a872b05b9275e2ef921092271cfc3a492c8831f17ac0c748a58b921384306488786ee0a941da486f8bce429445c81bd05d61e12419c7950bb218023dac1490c091e7e1d382ad02b60ccc3a283128e671b6c05e46b5a23a06f2349c1bf23de040233ac5e1029606f2334c5650b31193e3008617a22a1e122ddc55d218d16e62f983af0f1d146e23985c50b4d0c3e0ad83a7061d12963908776893f0dfc1d083c4812f0a2c14780972479104636583ca87d70eb436d878c87d317943c7878b070e1b3485881be86db1d048c64369875e17cc05e878f0dae4632182c3af23550b9e1ac8389076a0b9c13942f7893e12942de42f585ee0d4417a41fd8d0643ac2f881fd038d0b5632d825503cd0b3e023851a850f1174208427189ca46c212bc0630d0247820e7ceaf1d6a080c6dc41cd80ce03820dac6c50169043600a88a480df11549784027940204a44f540259a4e01bc0128833021a009c011807100de00940868027004620cc03481b5044633446c884bd096e369c3728d98836b01bc0128833021a009c01180691abe331425e84b71ad21b946b1410d821a359c10e8d32821b088c9884025804a322a037c6e3004a322c037810d1ad2087c6bb410d804a04340138c8b00de008c0e68071039e01a425e81b4839f326c6af41b5998e087c662406f8eb201bc08680270046001432781e9004a322c0da8d6d043e08246bc8d550b7619dc19a825680df009408680271916008c036806f00ce07342dd8c95039e12f46af82091a95073e6628209198506d60da836d06d219dc18c85b50ce21e4c086864f004e008c00281e9004a322c33b81cd05a6474c3388c9506de0da414586750b5e16e43b1868b067e148492f8ca325fa1e043da41b5821a009c01180052376193c0f4801503a20db42dc81cf05a606d212bc36f06d201a414781f6839f193c0868027004600140f48015004a322c0e8836f06d20db42dc8313039a01a40fb828f0d2e18f438b8706839b073430b8d44839b08241068d58836b1c1c35a40278082009a086c025021a06d46488c8d0426324c8c180250426324c6508c890b6a0da42d785b90ec61d642a98c99193e1e3c29886e90dc6) (ReplayFast.packedGroup 6 0x1406b534990aa143a910c381244103b632c83f881cf03ac0738dae81cb4d240768e6901ca379a076c0e901da36ba9a5c13303794d267508e4f01e636da126c5db049a06f2887c0a115dd3f8e7f1934b2692081410e910ea6973f8c112820f221d4d266fb82111f893f8e7f19349040208648875349a022080c7114fe39fc63f2c1068dfaa68f4d1c9a48205043a381a9a4cdf904223f229a3cff51c7a080c80f4ca38702010c0238ca2946f2d9c51b4f6d82963cc207ac0f51cd203c46f340f581ea03dc6d74ce19eda33846ef4c0984023d3a515ca39052e28aa513c299181128865108a26a68b216c3014a3796d62ddc14c8a1a944f289c5da82a3146d28861538a20a6874d141539342a68b285414d8a1aa6870a745bb4b67a6862d9c14f8a12a6870a5c1528a14a683413499fce85048a3f5a99ec5db071a4cee3018133037d4ce65b582a314354b8e1cb92e2a557137426d8c0ea48f0e449234f398bb60e349554f019e7238540be8f0094430a6c1508a20a66f0a7c1528a8ea66b175429c4ccb801e332a513c29d052a289a008c011000a04fa0e0c5e1029e07021e5c3af0795427e2e7909ea6670a541158274a663322c93f932fa2d212aa163c709058d4cb61559300972f35144434a8b95162e5a5d7c3fd0a452a2e5d78a8aa6570ebc6cb829102e94a0e1c49282a65339946ef80e51d314c9e8e481e90cb61dda35bc0070d6d4c96003800501b14c8e0f480110c520ae2990c1d7003a004c0b88318a63f1b2497fc71d0eed0f2e0d890d5079547d61c991f4a34b178c06292fea2a70e5439891a522a6491a98ec1af15e94c6e2e7851ca16b42d44eb5319829e4ac298bc395234933761cc8cdca62b0df49195313874a09ea988d20124fe1dda987c1d91e9d4c361ba8377178d0bbe70a8e17084e3842133c26705dd1c0e33f8702a613136408153078252144a982c22b0532456a981c39307363162980c22b06f21e826c4c2ab0642362297fc6d125cd15163178544858f048c1634411870a104297ec3852619333e18e8ccea353006400991a8a5f30e141b85283863a4a0a97bc0190026035a8bcc74322f11fa619082f28b3f09e490487e90b3e1e82979c6c322821dda908c39b24214bc615a8310a5df0aac1624d4b871e352a27fc4ff0e0d45561ca91a50e6205348aa51a58bbe469228ac3e10a294bb638f90d0a1970aac18e90caa5d704a45ae52e98b061d2c3b652178b9e485a973c473099e130a970c0db03954b7601b80b4a5b7053495852d985660c4a8bcc57b22f14b5e1d092d386fa0f1a968c6c10ee94a2e1c4838f18b148be945835a85fb0f5c1ed922f05f90bde17b851c8d8f174436348ab818622aa92bc71f24ad1b1e36392cd8e3a1dd26bac3a91ae94b061af8312a13f1c7c3ba42a9874e427a140c22b071609cc3d081ed05520c3a04cc281013120960ad8824a5630e54398915513ad195e95c815b0cae0c3a956c39b19894a5e1598370a52b010469fc65503d134ee15a87158e2a453213dd0a5117234fc1b58d3a84ef09ec1a9827691671d2c0b188b310623ff2684c4df1a114a0e43992c3076949f61c483b89a770e6c69d4caf872632ba92bc58f0ed14946339874ea36f01248db51f5829e178417992570379432e1da90cb058946168c28c250652310a8c2c31f064630aa8a0c25f04b601048e4509b8032002c05a410da136043211bc72124a20e0c6b49141046e39946b4918523e949460719250a30b4614936c39f24c30e0c94052519ad21abc05c46df86ee092236ec6dd0dbd48f616e804505b548be00d800d0165489e2f3839b03791df61c1872b0b9e1df2437c39b10dd32a61cd8ca8a44b165423852118772429c6c3520789721e1a902c389076947d615382a317ad2ebe0a68149175d47be36680bf051915e62bc84f721db0fc48764d4b9a961e1a8f2c1d503a60a2a8f0d25705dd46ae946839b0bce48ba8d4c0d907e935ae2ca8d6aa34b1cc43c451a389ee15e40b4c5cd07e214720b2c16902ca00828d0d15900da0a228acc28f051219f48c450f98706486a6edcdeb1bba08146ed46b7800a036a11bd1591611026604c8236879717441e586b721f134860a18d20a333481429c518f86ee0eea6c6c7d10f96064232fc3a71b190b6632f91e505b134fe2f3839b214a22e469f518d875249f232fc2d90cbe0b728adc399018a1b442f184cf08e64822658c2ad19612eee5dd915b181542be2f190aea30b35a4390838301c62c6c58482990ef2174405c8b572303028473251418ba245028adc29f05322f5a8a0c6c10ef944ce1158246a15315ec854511d8be2072a2d0c5dd21c6217c29ec4c30b4214f288bc5950d221dba84fc5f102da072a804c3a1213d391e10d90088caf391c18946518cae1944375510f9c0237cc10d8e089f031b5c3c64da99b5237847af82111f01441e2678dfe9fb313c435ac5e10d6937fe06280fe90bb37fc7ec885d1c2d37fe6ff8211043a3f0a426c5e31099057e0af926c859b0dac166825aa1f316e405e85f30cf23562867c2a7053a302a7f8ce192016080c7ef42cb87020b2c7f84dff9bea08146ff50c7801e07d2860c6c30dd9380e1038e02a17f1b4475350138d0e1db238bc4fb0e7a1c5c67d4ffd8b061552717c41d1c5d3b1670c805f1d893fc61288370836b06d412c4ebb838e)) (q (ReplayFast.packedGroup 6 0x1c0a329c7470a9d0f9e3228507090a0f9a325c37f0ef11876373861d09d61384325461d8c3a13ac27080b91b5e194c27584e101721bdc7324711801e11ea37bc4eb09c202e41058e628ca7139c27584e10172399432982171cc11aae1208e788ca7018c01d808c8c9702e4736461d89c213ac37286e7017218747438215043e39ec7458c95104d18761118e648a971e5493445499bb608741088f4c814f00e405345278186135499e449d8706172c90d447787461e3a21dc5ed0742071a0eec149225e0c846c6402f805e192c0ee4271906a14bc30e85710e222284435420d8a4613dc0a8851d0b5249220a8c0610072149a086c4170d1a1d443398757021a0034002800b02a2011c01e820d271207e48c482710e921ba43738235239e1a7c9b59110841b4b940868151007a1d64024820c84e309c421d908f084a425221dc42908764222138ce451c76108471a420d9b4608341008dfc84af3684844906f085a423a0a8c10d082e4b943ab81510076095c9c484770426127212bc10d02a2105c01d8757000a4b9412b827108ed12768279043083640ea12bc67321e505463398417021a00143ab82570a9243cc2a5410d8d1a19cc20b875702a204343a892e50ca61d642a4854b27121274701903a893b10d424e90208a9741bc21a908e8a934b9471a8e190f9a081c705410d8eae19cc3a8868d25ca0544329810d1c8a423c881820d20411276104904e821b105c34683fd0eae19cc3a892e502a2194c355843b021a128484490492206082480e410d8d1a0ffc1fe85cd25ca1bdc373849d021a087c821410d8d1a19cc91690fd0e7a15242a5810c8def087c82446ab9c6a440c70592e5040e3862329c41704ae0f5c1ff83fd0a0611f471684210852393471d865300de1b9c6da8e491c32392c12186450d2a1aac44c889d042637f40e88d3f03ce0aec1c0871104be1bdc66a4e2d9c8a087c827425784ae391420f907c84af106c2148e2c82a31d5c12b81511f5e369620d8f929b43368483e841921293686201842120ed11de7f68ffa84e308041099017200d0546339841702a23e7a12bc68d082e4b941eb83ff07fa095c6d28da104e247ac76282131d6d09c627285cd0d1a19cc36284ad0de2097423b81d104e1368687491b1203236849724da584ae105c6d24eb7850e410a6d2c6530d1a0ff41eb867325ca3adc0588da523d63b14109820120153b161438ff29d6f43a48d890191b43081c82142578eae4b9412b8da1209d36960e980631b323d4c39f89130daa1bc26d0cda5040e084c81091bd1ff509c61b68d3f23861b8212bc417084209c46d092e51d8a3d5412b8eb720393b1610990489d6f081c82442718d1a0ff403992e504e21b9c27288011a6a3b1481284bd1d6d3b161038ec5097a414a9cbc05f01154b963ac8f84805b124401692e523214e5682d841b20ad41de83b841b21114e4e21a8fd2a7230ebc0e35345a68a49a29c7c14d10e5405e80c841b202d4a4e0089292a71b0e5430bc5d90c2d4e2e2e6851ca713223c3a590de8aeb141c2ba53878b8e14742d8860e9fdb3fcc20d8feca3370dfc3bb45138b821754289919b0bfd4e160a4839304994b6e15592daa47f0ab4199923ea6c31704505936127071b0484f538186fe1fea9bfc3ad0f194df60ec8f54a6f74af4501531f819242c2915c06925bd38867108437085640ca8f1c1f703ea189c8f1482583c60794002862723110cde19b88249a9f0e1498f41c18726070227fc3991a9d0ade15b84fe86df0dbc01286a106c6097a3d1c3910f45025e8f28096909f0de44275187873648aa321c5c1230d019e03386428f8b0f3c3e2537996aa15745a95377872a2fe29bacdf9269d493e2ec924f0c014dce1c7838b0712300a9b8c16311594dbe80689cf0aba273209ac3410269450e0078005017540362b1856913bd40160e9914282af04b40ab4e139c26080c8024e039c0640341048e1a9c07087c70153598bb2176c2ea8bb0a5c703049715329871a19d2693c0c11a4d40ae0078005016536de9a5860281cf4ca40738db701e2393a70ece1b083a3872710d039083e4102112ce2120963854112902a8cc71c8c0ef86629c234d5c7084e178bb244a2708ce2926b238f2707ce171c1e1074708536d8c4e104a9b5c5b70b5a14829a2d3451185185e30b8602a49f493c43f536985322f625dec29f054a2ef2702c1ff042a38129adc1d126b54d9e2ca846ea6cb0e3c411536389b613745a453618b8628229afcddf1ee208447ae4cb1836232c29aec04307fd4d5e9ab9079083e422a9adc1d504b54d6620e8e30a6af10ac21b9066a6ab170c2e08c60a673170c2e08c1694274ce41538a12a0c315ac639415789fa055a52eca5d15fe0a7c57c4a5d854a0a64588479d8b86170452e42dfa2020fe43ce865d05bd3886710821f044238f2710ce2104464182515ca2b14a94d4e853918e98db2d7c2b58a7a98d331b4563856518d131b62b5855d1591296e2b58c6c946328c451f829714b54d462e185c116a5328e0248ca299c30e5c60142cd87020b32327c5d90c9d03d607a8ce0a69f3f5c80382031c294d362e884a69bf34d3470381ff1bf14d3610a82091f9106ee2ed87ab037547a68f488db052e23628f4c2a5053e260a057c0af00410abe32d91e882af0abc0ab4a1394260a8499c40d7800e) (ReplayFast.packedGroup 6 0x24340fc896b053a031475f8eb503de25c419881e91d5e073c102808d08c63b02234c015003603640618015121a0e8c96984691d3124361d186db07d63ae414688af06c24a22234c2a3053a26121f7ce450bae006c00a80d911ce25cc80683ef13361b6c3188015051a44348c443ef81860f5c14e912d072e1f4c85286930f7e21fc039807700f603fc48689b320660fbc23489b719ce3b0a819c55b0b1a17fc2e089bca04b007c00a801b0be61ccc1d7932b25c1391600d8e44a03704a40ee48e7a32a239a80cc1330bfd405e26a88d2a01f4b04919500da0164e0426a8fb311cd0dee1bd83a32501402e266894a9c93076476f433186623922803d12d08e6032426690b09ab7170c4a5446987b20f5c23486e91ab532b6392858f19593fe61f0903a9c8b17cc722443987b20f742c185f108713fd689d81370a493fb61c286c30eed3efe1c292389f770e2c1da4fb389ca17441ed4fa98d22356a7c7c56d00fa06527bdc291075e05be1ec801f002a0f7489885ef0e8605bc2ac4f53852e33c611580c919e13bb638f85249d8b1b0c9484eb98db60a3a650c6c3194138861bd8e209d671d743b08e229d3b0ebc9594e1d9c3a10ac21b90549d23107c6f5433d867a024a722c733075e334228fc3d707ba173c28f4e2187424a0270cc6910de900061ec8f9f000210747d94e03910220fc92d4da59206255c0a5891e93c33ebc7c985091de1270e49b896513ae255a4c9c6010c06382c9b749918ba617642ed85d51c41263626d86028a5717642a5448fa22a17f2210d25512490f6e1ed83d7254102de2108691016d108630985cb016e014c1ec801507ae006c37484eb09c2108430788ed1396380c2e985e90bda11cc4e989cf01b225d43b881af01860e6c6628ea31d3e3a7475287cf0a56123c40644078b960f6c1ee840688430054006914f0045101e0d88990816f014c210861324aa139c27588ed09c2272c006801b016e263420391808843024c19f86310c56005400681e90672462489f405380a6391420b923b04af0054006808e80a7095c0298421138615a472689bc884310847228417002a0034275808c887305742a8442180a610e41ec899300a6108470c499387ae3e1a12bc05304ae36944f0899287673dec1d98f689b4b3a446d249e1882e391400a888d001a46fc046805307b20f5c3af875909d6148c2aa89e09d2310cc20d83d91f3136961ec83d71f1a109c7c349939326014c1ec8f9f07ae36924c9c05307b2264c7be83d708363dea4c9c3b313253a3e82084332065264e1eb899308363da24c9c3d91ed5095e029825708730f6420d842d1f29095e1ec83d704ae014c21c8993001a0054722841700a60f641eb91bf111a1d7c3ac85550a46184c4f0499393260ecc8198421206910e61ec83d71d1e41a421c90649d1f109c210907293270f641eb9395084241524c8c5ed0b79227e1d592b280a70034315805303d235a40f3420d913e40fa029c3d91f2e0f5c029820d113f412c20e9036841b014c1eb889f041a105c00680151c8a02341eb8cb30dd2139412e8e85206e3b14826489f882e014c00a8e45113e32cc3749340913f0f5c106d045083240da029c20d113e1ba4029489f87ae1bbe7d4841d1f1508361eb820d1d723ea2106c20d0dce014e00680151c8a105c047863107b20f5c0298419113e1bbc0ff833b23124052029c631002a3d540ff82132036014c82e420d9c8a105c00a86f11966097410646ef9fd2084c82c420d882e18c41eb8eb90dde003400a8e45011e023408384e5132207fc109820d202a014c82c49919ff212f4759420d83fe084c1068241131f08fc748420d882e18c400680151c8a023c1ec83d7131e10141f0899313224dc410691890ebe403a377c00d002a105c722808d07ae1bbc83c8ff5213232cc272824104ba3a3c762c491131d3ae620e82171fd13ade0a4814d12fd3a2e9ab8429087e10d48344e7b8836109c7154e4d8e3e279a724c37b2511279e1eb83dd2635278680689e70abe2782254c5ef095139161eb8e451c9210a420d8de29c9710cc7194e499c8a39241ec83d7086a3e1a724c3d91bc939161ec83d71f163e5c20f8de89c770f641eb86910b2a021c2364db78b0645b237cc5db072636da333c3ab0391192625a8fb8879b030c4ba410d8cce0f647cf8e2f083634bc7d7400187b23e7c3338417079a0054006841f08363e9c7d78df1021a1d743b18fc11f7e3e1432486f90dce1ba4046808f062e3eec7db810702f63cdc755805705d614dc0004e3587b20f5c71a8f8708463e3271ac419085e3e62717c3d907ae3e4c20c8f9e9c5b10dc7174d2f9a5e3e9a44ec3d907ae13a444e44a987b20f742544e2187b20f744bf84a9130138661eb8f889c1f0ebc9304e0b89922262701c5eb219134be69786090c164322333c3d71f250fbe1ec83d709be11a217fc50d07dd098e333843304c50bee17f82fa9bfb042475c4db580c622326d7c5ed0c1d368e7108e0e9b433a8c75085fb1d55337e66f8f2f0a623e7266fc52f0a5a3cd266accd51dca141c7764cd58a1614247c74c95896e3aa2646c5cb0c951f1e0248c8d259d18fe16887c687cf068c047408587ce4384448863e80c30184042489d8d22119a44cc69119bd21ae2ff887f21c6469225dc4bb101d0b4602282d08e0711cc7e346f787b2)))) (q (q (q (ReplayFast.packedGroup 6 0x38bc00044b7896e10844c8462b8be6447a011c0230c560034049833f03d21b0c48b490f89d23392426c5d91319008e48788d3124a4e044a580a1004625740b789650bb248ec4818d5b109a132493c89510ad64afc49bc7c30bfd243e011895d109a175c2728d5b01c648ec2648903121e15bc2ff887f214a25e448f912f23f224da4e7cce909d922d61cd8674843b3604101821d2045047608e8370840b22d41028213042e07fc8084205840a080472349cd8d221db24dfc5d90baa27a24d9c3a30f1924ae4b284ff125526464e68fa3097a3a8225bc421139a12d425b8ea6909b26cc42689451322014a016c647005926ce348884d88421bca305c3990da203144264023804602dc30589be887b108c21e8e24804702dc4d9860909d6006c00684e1016a008a4e6c42107b23e5474f84b91f3526ce21089b3016d26fe21089b38de626463b1809292f73d547028e128843190c2104631842a07fc10b8e08884318c42104023802a008c864463192f62644318895d09d60054006801b24aa02ec047811492f718c44bd49af9f8a3f441048df6840b4004102902c932318c44bfc95d12e3164c05b4421884225c446948ed816e04342c888ec92f725742c880b692e3133c4a544218036003405a863112ba25c4469894b0c622574050842092e302dc734860b0c12329486446318d9a190c48589710c62356c4ba893e92f30e8487249758f2a4d924b8c643201525be82f9057083a416a4b5d047206a107481e491786fa487c96949158bb21e0a487c8d309d22512485c16f12c9241649f86378f2a2592318c16f0c6e18c491886e091ef0a8c0ec8e7491e702fc8d5466781a2199a478c09f021d235e1c583ba919b17642ed89808e0703448da459b9c6a0f641eb8f891f2a10747d044a98b361ad215ec2bd1ff512062408fcc80030f5c0008f9287df17044a843dd8856389a1e6c3d907ae3e547c4841f1bcd05be0b783dd079a12a438185d707de23dc4bf84d501860e340df90a510fe23342ad858f0bfe17044ef48cd871a014c4e788cd1f511c0e1ee8e4487df0f3425483dd02de0fbc38184170bee0f6426884051f2a190c27647038e0616544a2470387b20f5c7268643128a356c34884671f52132403981af0baa235c97d88f311e2348c2ff84f10e05235e1c685d50967030c25948cd80e612ce153869287df0f7446b801b002a03640b783cd0952007c25983ef221a05e21f7c16f07ba006c00a80d911ae12cc1e683d907de23347978e93097a3cca466c97102de0f7400d801501b2235c25983cd07620f64466929b07d616a4482890b21f225bc18e8f7d0eaa3fb45098f6a921714bc20284bd12ea16547d5490587b23a7c29784051d4616544ba48cd92e218c400a896b21e203140f78e9689671b6c48543ef803e0054006801b221a1d1419d86db200a0c521e6c3dd02de007c00a801b1ef640940b880d9079a0fbc25988d7120a2334485c96b018a237e14f8e98919b1b6c1f5910d0eb625c41928eb71e5912ce812801b002a03647bd801f02e20f64259814b029e233448580c30e8a3a7c29b8ea889670f647978e93097a030c0648f330db6237a1f7c3cd0ab60f74812801b002a03642eb816f1ef6007c0b8891711ee25fc26a80c3071a3a4c0df8eb70fa642944d787a710fe44342ff86cd21410f360b78f7b07ba40941e689911c9a1324029801f002a05c400d83ef09be0364259897b12fe25e42e0855d09e211cc6918d1f1f8e17fa259c4b3119a245448b80c30aba3a8a259c4b30aca3db2259c8f713be030c2b58ea287df273c48789cd12ea17044cd43cd80a60f7400a801b204a03646d08899079a23b21eec9bf003e00544d989bf1ef60f742eb816f07b2007c00a817107de255c4a88903123e369427881af071a266c33a8cf31e5e1f3c259880c87bb26fc00f800d07ae0f742e7871f1fe926fe4df8c9d8b1e39324dfce3b09524dbc7d98d5b07b20f5c4a2895712a2252c2eb84d1080a13c423983e10bfe35fc6bd8fc6937b0f641eb847307c235fc40744a98b0612a24dbc841110926ce2f9932b272126b620284be9337159480c9328930b0eb475c49738542463a473d125077122760508e728c873ecc20882fc87df16fc6ad8fb30d820bf41c2877a87b716fc1ed8d5a84af133430141cf89d2021c089416f927e49e40b7923b039e227427489b300a6073c44e84e9136626f40b784e5201a156c2c1825707de239c8be43ef839e175c806889d09ca13a412b83d907ae0fbc4db89bd137e25cc23983e109e210140d78d7f0c86203439688490f1a1b3425f425787460ebc1d483ad136e26cc4df8973135a266c23980c9193905be0e7889d09d217dc0b7825700a63dec2cb490d875e0a4212bc4e9012626ca0b7c1cf113a13a42fb86310c56007c00a800d02de014c25489b3121e4dbc12b8339067e05d409f81e9231237e4780416f8eb6165c2dc816e913b073c806893f0746261491d829106fe47e4944833f113a1d843ad890d0ef12276006862b03d218c400a9189113a023c9b78df92089261693c893e921b16a423b48e78b721cb405e86cd075e0a444df81cf0bae403400f801502864cac0fe8e3b10ca26cc8da87a7080a02fc2624469a14a32ba1f7c5c31f6626da198d0192259073e80686310c560054006801b11ce391406c83ef08d2) (ReplayFast.packedGroup 6 0xcec4ce874f02f21cc40a78f3497b705e418586e90ed926862e58633002648644d390eb1efa10148b189a084031e845ed40e98bde45e202dc0e301d2346c10082e506722624153805a840334bc1004d29854a399268dcd29054630266048d1a8403074c0e88e611cc608047334d2981c60b946944d2f801600640594d298546016a5cbc38d172d348e36d828a90030cdc7ac823f1ee50cde12282431e9d03d61ae87fa81d303a407182e501ea0a8c02d8d1a81eb027c07181d30016075400981d105ca44fc68d805b054e0a74691898913060e9c19b828b01121b9c07a405b83a63d740e88f4f03a644fc00580130406377c8cf916f011a022487488011e563dbc20b819f1ed63da402d852f1dc219343e24d2381c60a9c14e898913060e7c8d44d1b83a60744187cf511ebe07fc7b340e981c6074c005801303ae074418d8db901120c3c071800b002607440e98db9011a027c00c8d1b01c6002c00981d103a636e404680190402086c7b184631ec203a406c8e969813074c0e88c091eb9346e7a6820f1eae118c7aa80d91fd51fa615587e89a1b1d0439d8729213d33fe3588cff0f2216a42d9877b06c21a7a67fc35d06ce1dec2d6869e8f271b6c3c94cf581422c2a674cce91ba63cf40c48ed499d333a46e381831e1d33a60bf817d1c3d23b614788ed051128762668a1c99cf39ec7124cc58c7a24943388466816b0a3c8f28902801f003c00280b498bf317c0de4cbf995a440409a44e38bda138a64ec38d053e34346934c6f8bba134c20284c4959708d46b749e9998a13546b149e789ba16624f2c14b0aca09324eec29f1bfd274e1d580d10385272e23984cf0f7e21043d380fb092a130403983df080611b24e1c297076d26fe2e08133a55a04cc1de49bd8aca1802000c0cb000126462ea8916931b3674004913c93031e5465249458f2a25121f7c38f1949096611690ef0512434c1f7825892ff101429d45218bd611da28ec52122ca14724b8c6d11045007e00f881692cb17bc3c5495d8d424a424abc38d1b1a06f24a8d31f225925161c7864e84ab094412a83708e0b19cc382863c927f1de42d485af0f1e43541b64931870a4bf46a7877b0d7218f20c7c745031d24ae035840e924b1a5c33d863c923f07ac7aa478da42e427c1af835d22321e3436b8728922f1704300491389e2175429d44e38b92138c30848b7a41a161c45b48778bb64d2c2ff483790ee14dc41b4001800242aa485c00119e905960008164905b000441646dd80021b72481c00119fd0da60008368812f000404b436d80020db247ec001122523b600092f491a7000493546d580021b523a4c0010e91059e0008166825f0004097472980021ca2466c00125911c6e000871a8153000405440678002019a44cc00122911c660008718828300040a0463d800218f2010c00100411e0e2f787430f15041e0838d348c87019486e4637808a46e22cdc03b03d115ce410854b863a49f225dc3252421068603181a0896f0154214857289674c0440c43bd89aa0ef221ccfe71ea902be0ec824a8157000405580ae88433cb46f0817d1dc5029e053813687af31a41eb43ef8002196c97a43d9801245c21ebcc6b18de1584565434797d215ac54c416fa6be05bc6f582091ec505be111820b1bb9014e445882115d6006e19482a1068d000600d895d02de0002011c4ff214644b200ac333238d003615383468003000400d895d131a0034000859507ae21fc00d895d0046014c3ca8015119a339a1ebc3d9001a008c00d895d00a622e4295872d214a0f5c30281431ffa1e540008595122e0fbc7d74001800225121ebc015123d000600d895d0046014c3ca8000821b0a948c74053801a0434029858f07ad043600d895d004600544c0838d119a00344e9810d1c7622647d488fd099201cc25943d7803625744f285c10c86277400a88cd001a014c2b484d70b0617fc4f483d710fd005600a8c9d0019101e26a912887df25442ae8956802b0054011801b12ba18dc0068439003625744df83ef0046264443f88b912ca0e3c2a5872d138624ac95c815b0676471c068893111a6405c1ba82a722510f5e27883d907ae0f842028d7b13790f6e2028d7a85fb034495c410d8b2a003205bc5df0ee213c42e085fd10fe22e442f87850f0614e41aa84ba802b0054006401b92e2003200ac16f12fd003600680150b36257200ac0b7021a005400d840707b6182417e43db8b96043421083d9002a432468d8d2921b612f465f42fd81b212da006c00d12ba02dc69783db001a257405b859105f90f6e006895d021a23b217ec00d12ba043426984cf1396495417e400d87b6156c481856b001a25421edc3db0047008c49f43db92160f6c08688d287b70e3c2ec89e7124a0a941bb918f224e207c42d859909920f6a4f3c2a7071e17646b489e7224e0dd449849e787de147e1c286c32241007e45c84fe801b007c006851f13ce1cac09b4ce79c16180a652c37506560ee24efc6d1249d252e1d5920a84f720841d292d5063609ea482cf3922ce09bc92743cd8be2199a086c10d12ba0f342cdc16f004624121e6c00112950436011893f1296014c20b810d0b9649bc304859b0ec60f6400a800d07ae023c1d983cd086210646f249938bd61e2a4c8c6010ab6264a4c6c91707dd252e4a28421121d245e2c58e4c8003)) (q (ReplayFast.packedGroup 6 0x19f222ac4551bdd0a1e1438f5b0f8f041c10b8fb0850f19840248d2b08aa37bc6c880630f8e0a1c1424d91820e3ec433ec20b1ec9115608382231f610a1e7ce867d1b21041e7bb81071f3a0a1c6f7910308a9041e0838ea91b3a36547d24d9d820e32526cac6e71b2312f47dc4107820e017c0348def042b3d941048f76820f041c7ad82151f5a3ddc69591d91eca1d8c1038f829b1b0f9c7c142159eee041c7ad82151bde34ac8ec845584123d9210ac55b00921174047859b10f60d043928768820f3ddc6c68fa508aa08546f7803d020d36360ff8f651eee08546f78287116219247ce4d89842a37ba6bbcd771f0507fe0ff8f769aff1d8c7c14d778ec63eb26b3c73f056a0c4a31fc5cf0e3e427c35d86b10ef21d941af8687229a18f2255c4e10c250b4e16991c887eb0024002817485130f2431f40a9874a0fd40544259a36e12aa0d9c38d194902a61d2822d051207c41c28259015206cc94b4259870a0e94116836f221609623c6cd0d0e3e1e326b1c3a506d60ad44764d0186ea34024d0c5cd1341244e2ae89129abf06c46ca42ff80620bfa6adc4291cf534d62178e2c9a5f0c8496d4c9b8bb6326a382c1d70e091e4e2e78d2e80c300e40304655875a1e4a0d0c465034100be160802e8b3719542cd4d318896430a140c2970501348e1c88d7698ab0e546c845419d7631521a4c5dd0a810be61c882f885cf0d241734d018712432a66cc1af230d331e1ba9282995b17746984ca18142357a5edc399215d2e961a08ba492cf0e4c6c4492786764ba2490c38d021923ce1d1829091cf20c418a4001a2fa00048da4135826a322c656480191ce180231dc1d703a62f6a1e0cd0110fd02ce1c280b2866f02c46b341d583aa18ec36181d583a60e7c4c48cd9053623644c18957034e259c4cb83c103aa0cdc1d28323130d0cde19b92d483ab074c0ea828b05121b3447943c186ee2482130c2ab263106d60e981d1135e07fc10a8e0081df0e346678cae81671b0c9ad408d836a038c00581d10032023406c80b301de0f0466c8e6481df06d404681d101b2336407741a783a6075466340ef83a2023406c86c101de200449040ef81c6002c00c81d1011a03640598e6481b30e14650408d81c6069c04680c5124d0236130808d01c6004c00c80d90782036c72740d984c2038c31c86330026074400c86c101b63a948da8e951c9e09143708997217e260a046c0e30016006406c80e325ee06d400580131a4609841e080ef01ce137c046426183aa07441c286c304c1348e07192f71c9e348c9a18e649a47030449341b581c606d41cf4ce5937215a44d8499d871e33924b6c96d133e0c8c4ce4ce58f2a385a66cc2a70546262202dc49d00b522ce19d88b2998f0eb46914bdba6420cec18849c58bd64a6a19bc817214a22e44d34241900239bc19b8e61048239924d5c5db225d26a614b83b4934f32a48f7928c934b050c29d49a38ba24b424abc1d303aa0eac4ab49618bb21e1a4aec56b122d0e7e90e839e9267074c0e8829503de07647e1492d8da20324942491b83b20a547ef48ff8bb6349a1cfc95d073e0e741d183a1070e24844b0892d123624cc49382ab035e1dc498087cf2476361c47f49a189be331a4aec1d503ae0dfc1b885af12ba00924abc0d10511254e2748f54929b26bc4a3ce0d040640024a0c4e5022922de16089a48c770e149ad41b586fa002c0ea81d1003206d49ad45498a92376c7b182031ead14060e981d72175104e2e39258857f1cc48fa413d89ce3392037c7310fd1016e02d859311fe016c2c985870afa164403782bf128218b400583ff0c760074280813d0b96104c094892c8827004c31984130c7200647728ee719b21064774860924cd16d62f0814b12ad0afe02d85911282016c2c9801d0b0e16440058013011601bc319857d082618b41ff813d11fe07444968129057e3b9c20f8ee4857f37146e18dbd083a372c3b1875d1b820afc6e6406f80b6161c4a6405b80b623fc00e800b026e01bc2e588b7129a04a4775856112a50f0649080a1128d069e005801901b302cc208909a80b7172c6d781a703aa075c92c860f0b6a26844d1833b078203644d383a524c60dc4472838500b5269e4e286390c66004c00c89990dc2038436880c91d8d03664d0838d00de0dd42e58daf034e268c19d89a700264864319860f21d6174c2da81d503ae00647bf8f7d0a5e14b479681bd1f064294185881724c60dc41da80d9070a0fd48f449a78b96254e90c89529347172c90c89530b9648646d792590c6618ec3a7801d002605e48758cdf1f2e3eb429b8f309343172c6d7891a92db0c7c19489aa834f0c6c4b692630b9607540eb921924b2183c2da8371070a069c02d88ce834f18cc0058013003a18ec0bc874f034e495c09f496d8636172c0058013003a0d7490b877b027e490c3098bdb034d01be4d0831b0b96002c90c92590c2626a44b6909f0e3e4e1c037876e92db172c30785ed0c26174c69a89a7134a13c44b6839b035e1dc4005801d027e069c0a181bd0fae146c27089a29a6b002c009801d121205c409e81869343004c00e89a11212346c4b69243134e05c40a588b7134a158479848b78b96002c00e871f026e22da697c71f2151346e2e58dae9343172c4d08daf12d926862e586330026007431d81b7243249644d389a11352) (ReplayFast.packedGroup 6 0x21743488085003224644e8807d1bbd02160eb8d7300660cbc1948908803307440e9885d1fe202cc02f805b014e002c00c876301de17ec4bd84e50dd202ec04240ef83a607449a740a7873e074c0e88989132a03dc483885d065e1a44019898b0ec601f42b78e1480bf02cc1cf81d303a203bc7f8805b014e26244ca8795132e069c02f8983217a261a053c1d303a203bc7f880b3073e02340eb80a711ca23e43ca88fb034e017c03088db11c624cc47040a783a2074c077885d014e03c4374808481e30454053c00b03a2074c077885d0d2218b405383ff03ae02cc03086390c66004c00e8019017604fc2e886c10ff6139425387750de20d742db85b30eba1d443af90f322e6153c28081a912ae05e2077c0b300b603dc15080ef01660e7c0e981d703a22704030899f03b204141038209041606d40788dfa820b074c0e88df3043e088c0da8fcb01e31d8c3488ce51bf103be04680b301d603bc07880f7873e26240ea899505361e544c181a7132d03c61cf82a1127503be2c4924481d70e7c47282a111b1029e059800b00324e0c05d40a583a6074489f4089873242ca042c1d1048101361c1913b0272013203fc5ed00d1017e1d4805e80d3172c93740678ebe1dd2031c71f234501861a08d7280bf44c43a28d970c7501761ba80ee80ab08746c08fcf04223ffa027c5c709ce1614306404583de3ab201dc5ed09c2184201cc3ab25f100de04688ce8067074c0e889af036a251a018cc8b008a148a016c6f30d2e1bd2015cf7700563ec402f8f91005a10dc6f7841d1f3a01942198fad082e00e2016c031005a37ba018c02b050e3ec2016c02b1f62013c0168fb500663d9403180311f7200ac7d88d2b0cb600ec1578f7703d20a1416a825104421a0c7c18f9d05960bec25e8cc905063aa2018cf7700563ec469582230416085c1108def1eca3d6c7c1803b05aa07ea016c02b1f62017c7c88f770446082c10b82211bde3d947ad8f83006239c4257802d1d5222c47dc403187923ef4031803700563ec402f8f911a56094c0fd8fb90cca01547ce844b089e00c47d2405580563ec4332803700be3e4425a8fa508c237f47d6817b0336141c41a8f34806f00ac7d88037050e37ba01bc02b1f6200dc027c4551eb500de01b80331eca018c0158fb100be00ec7bb82210c823e0c7d683c9237e36d466f852319aa155463c4039842e190401d8f5a806f041c019c02b1f62082c7bb4031810a3eb2017c19d131900ae0158f6503fe00bc6f7859b1ad247aa017c21500573ddc0178f5b00563622017c02f005637bc6958f7701e203ac7388ea9008201a48dc402f805e00ac6f7805f1f2200cc77780311eee00dc754804f007220bc3d9807f043e10d46bb403980723dda01bc037005e00ac6f7805f1f2200cc777803123963e7420f805500fe1ec48708039805637bc330821f1f0500de0158def1f4a00e401b828880733e946f780f71eed00de0158def23063cd4028805f1f2210c401780331dde00c403f87b121c20fb42ba402f805637bc0198eef031205f47c191831e6900ae02f8f9100663bbc0188d2b237a3d6c01b8e7100723aa40178f771d5239c47d2805f1f22121c11f80a502221edc10988291f0600ac8b7842d1f5900be02f8f9100621ba47da8491048a3ddc052802f0f723e7444d8d3123223ee2017c24500be3e442488031095e029420d87b91f5a1f643ae802f1f7900e601b8e7100be3e4469591bd1eb6193403180331dde22c47bb8fb900723e948e586e91f3a3ed4248802d2322106c44d8fad21fe1d7417f8fbc807312d4053403780be3e4469591bd1eb6193403192df0cee36641d282e500663bbc01b8067007222c413e8105012e43a48d880891f3a105c23281551f5a3cd402e806080cf118c65940399d5200dc0318fa50072019c053d1931f39019e79a805700be3e4469591bd1eb6193433b8d9905ca018c0198eef080610640308fad08ca0f9c321406199be1f1201ccd2b237a3d6c8c18516806719dc0e9805f1a5609c42948219006637bc0d080631b3200e44448fad25be0e9466f8119032e018464783070042019c0e482330b6216a41b880a705ae44e2019c033043309c42b88def0432117c22486491f5908662b88def04e214a4695888f1f3a19f47d682191eb618dc0348d951d51086610c8d7e8cfb15c46f782710a52223c324ccdf23060a222b8c2710a52068423188891f5a054466f42718c9209c42b88def08c636d22b8c05f1f22460c79a8661105643ec3b1875f1f5a3ef421a81850a0e15c2330c05f1f221d8c3af8fad19223ef2138cfa50c9200cc6f78db508a23e741388c948aeb1d7c7de40338c92474c7ad8fa500be3e44218803323063cd43b18fc10ebe3eb42fd8fbd030a15d2324c643051237ba321cd2b237a3d6c28bcf8304263dda22ac2171eed0a267c1821f1eed0a1e1118f7683ff07fc7ad405f80be3dda083c7cd1ec9017e0838fb1050e3aa422a86431f3a017c22b8fa504163d94138c8b10c91017e083805f08aa1f1c7ad8661009221ec88082710512145a02fc2871d52115402f87c71eb601240838fb108b619061108d8c8a2f44240f442718f8e3d6c43d85030c863e740838fb11f5a109c1438ea908aa017c33080490a2e3ef4320876b237e07a40478f35057605ec138464388aa041c7d886430d06))) (q (q (ReplayFast.packedGroup 6 0x114483c42cb879e0f4416590550ec641a2165c44f089a38aa104c08b079e0f4468f8d1904123452103c287099a0b2c103893c859717042ef8771079e0f541e883d30f2a0e3c2ff8fcd10fe22041a6885f10aa200429d817f0a210a263ca83b8840f25e4103891c850f258c045895b0b821754103891d079e0f541e885b90e5a4cd443087a510aa220c28885ff025224bc1c183cb099a2522104c4430b2d081e04583d507a606bc2f0814b040e21a43d287d7037a0d5c43885c112b5022e92189550412258c14382d70596022a143c28922c60a1c2af89428597126c165852084130a1c2ef87710512458c10482e31286157c17f81b705aa138493942ffa2c6250c04583d3123a0bfc45d84e310ca02fc46887a719590b8e10482e285ff022c144916307aa0f444a1891d0abe269421d42e3850e177c3b882d701160a242819163079e0f541e98c890d4203b4171855f139234548ea42e3811632343848c890d42177c14483cf07aa0f441e9850f10a6216442f82af108214ec0d78493028610ec4bb42d785ae082614485c50412022a16bc2d722c6250a16bc4c90116172c8cb82d709964e044ed42d78992172c14387710c2217b42e986130ab649cc16ac91d120206bc16a42cb8d9a1cb4165408b811624f2157c3d507a61dc42ef880e8513022c15789bb0b0e0abc0458289138e104c4dd42afa4f20aba16ac14b04250b2e1ea83d107a6177425f92b50a71075e1ea83d103ad0abe144924d13c50a2614485ed241a253a144c91d05124a944a7428989920e6c10884eb11a10a1e9218954850b1dc42ef82128507074c28c877484470e5c10e4221a51a12e4654421387aa0f44109408b8116498c04584eb050e172493882830446088448e428380760a1a138c14f195e446c29d42538de2094638980a48447156c922408b8446252404591630b0e037e27085c90d821b1c30885b31a724d749a640438086037a045c08b04a612ac1119163139223bc48889d904e2171c4ea855f04a109c68b182231392065c141897684a7022c11185e904a6229447789770b961834264827084a717a48b188a5122236bc0ae85ab0aa6154412991ae81170a14045428784462522142c2230bda22944a4427d86ba485a045c22322c6022c47588ef11aa22942f4827d11e9022e1119163011612ac4e4408b82f6088c8b1807909a609c44bb84e1114a022c2f4856712f9022e1e783d101150a0e1c684d30421022e71b9081011641c2128c3cf07a23e5c7c5840d081e189c00283fc84470a14141890d050617ac94d822322c60942142c2830bd64a6c1119163050a0946922825112860a1c26c821112390a1e12888d511ba132c10e4285850a0a0c2f5929b0446458c2dc922d248a25544a188d107a2253c494855f053e40fa142c22308260a0e4b182830446184a141c2231a361324275891d11a20e3c108427d8ace087a138c38d0421094e33f82e28423030c108425187160e344b44241818a48220ebc1d723bd08fe42b85108447088c11f88d100fe247211fc5930ab6090411f9255124509068b184d9128508fe05082a522c624044a18079079e0f44081844110721ef2111c55b0b2615f4110c901043e2552045c03d00ca022a10fc5e1040e446c994421d8192084210cc14d198d0856156865e8427075c430853a8077172401d421187a20f4c2f290f7037d05a64a48169129d082e23c808484134e044a4420787aa0f440a5853a840301dc196819483ff175c40b881f21c6216c261859d0bfd07ee1c7877104560ddc10041d183a2167430541e9845a45020ebc3d307aa20320eac69109be11c20e9c4a101d907461cc84d512e106d614f91288353170c42641a786ee26720d1c6c30de10686298852d1e75067e81082ed1e95065e2c98dae82f33b8c0b3cb2314e204a45a5400b801618fa0b2c00b0f190006005800082a3002c49241418016331209fc00b126104e60058d0c8157002c055412f80161bda08cc00b02c9041e005882c820b002c36e40f78016240a078c00b06d103be0058d5881d7002c1b640b3801623f2053c00b11a5029600586d4811f002c3a4408d8016059a042c00b025d019e005872880c3002c466405f80161c6a02dc00b0e3101360058140806f002c31e402180160082019c35f0ee61c1a00ec473195900664d085b721d9004e3688cf080170064059839f03a6002c00981d703a201340478061003a068c0ce82050eae0c544b6830e803b0134059839f006e016c4e0801d00260064005808f0066339431683ff137226240eb8061133e07644d8808d11ca074c0e88fd71f923fa410383e11fc2019c4da40338c5a002c38f93830b1e2eba00ec08d01660e7c01b88e50032002c00e805f010e00cc09b405f81660e7c01b89890032074c005801303ae0744047888d02a201844cf81d918120a544cc915d12da3d4201bc0370166016c0428c08806f02cc02d8085003218b40e9800b03ae074402f819f0346018401b808700ce0ff489f8f4f1ede3b847b4875f0a123dd429188b680cf174436084e500ce1bd202fc05f0031021615080f680bf004c005808f009b1a440524033801600740eb81d100990066059839f011a074c0e8805f0032239446580eb065e2174019805b0d221d8c47c88e90ade03ba00cc0b3073e24ec059805f00b6029c0e981d10542) (ReplayFast.packedGroup 6 0x200c133403f87021a3439181df0d7e097491086630dea00fc251915080c3018437a439f852e004a1b8c5d9099a0db62398369a25a032436890b0869f161c452434d871e0ddc27f82970c0d0bde052828e85d71334173c6d112e90abe1c6829726a644b2143c0dd1d5500c60f1920100610a162e1825680d719fc0354271817e34f20f0c1e11a6508fe1c2841107f203b432e8776843f1a1c033406ba1d61054035830480b7016c3b3868d1a7600da10ec745231a16c4109916b221a1b5c3698067259a00da109c2b5261508462c18717094a1c841a080670e8e1da20f8d0f9094a0e0c39085ab0b521aec358893f01d60d94383878b0dae019a0ebd09f0af6002c35d86b103ab1d1c39e803682d71a643bd408b8da633fa032c08b00ca256a0b4c32b172d02362f8808d03950196109806502d605a44aa855d03aa253a0b4c06502d617ec0b4893d0f2a258c3a182910bde19542dc83871252087448e4169a47605a20ead279127a1e54108416b83ae13344a484d1128605a426a88d1010e07c44aa8691124e075c266894909a2250c0b484d511a2021c032855b03aa0fcc264869108de05ac86f87fb10da01520f8c0650ab615744a783f103a9075e2eb860310fe438c10f86cd03e225540eb878312c5075e2eb860310fe438c0eb80bf117205a41ea83d30ee213fc4078929035e34f448e41f18bae180c43f90e3043e1b340eb80bf117205a403283d10a5215744a7823f06aa06bc48e80bd12c613fc4eb8785125224d4396853102b6435c0f981f121d633f211fc87f055e08460b28962840f1cb423b416980ca156c480856b0aca253c4aa84f702d2258c07485cf0e3e43e428e4169920208fc032856512aa15ac2b7894307aa0f4c3b885d9040e08444688169099a095c43f84e91b3e203a0b4c94f09ee01942ad8168847f01942b5894f0aca255427b856f1286156c2e1816884230194480856512aa084448e85f1040e0f4c26a860b12520eac11f887f21c632f40eb423f840e01942b5894f0aca255427b856f1286156c0d481698e3e05a2103c0650ad6253c3ca820684230e6c26a821080030ebc000422389ca043a10fc3d107a6175c25f413f89ee1c7c890857b05ed04e636b878280cb0194045895b12aa04e409f893d0f2a258c2f7929b0e860a4449485b906ba24743fd8949099a088a09fc06512aa04fc4798962827f022c4ad9381129249e49a8894f0ee248ec480813f035e25e448e413f8116256c26685d7079e0f541e98811047e210409484931ae224ba09cc08b12b6084c09c8271127904e6045895b027e176409c891d0ee201944aa83d507a625147e6821f06360a144808287064a24bc10a8934850b17c40ae90b719de0bac49a42718116256c87283a1073a247449a93852476240209fc06512aa258c09f88f3127904fe4b1813f123a01944aa85ef253624a4045895b00ca255406482231e72133426885c112920a144a1413f84e201944aa83af0116256c2eb84cd09a225244a192b3120204fc4ae828580c6253a09fc06512aa0ebc045895b0bae0f441e9887f21c60a1436684c7017e04fc18242858bde1e42138c08b12b6166443f90e3236a02fc0ebc3d107a6070e2eb84c0827f16e42a3854d211d0196032813f127a070c24f891c838704fc49e834f0116256c2ea8065035e070c4b18771050a075c1a18143029e1cb449a839d201d070e09f893d07460f14032413f869e022c4ad85d5038609c449a813912c644343a286cd0dae1b6c8b58929027e3d4c49141398ee21e5409c41c3869e022c4ad891d05ce258c0e1881f10b620ca173c08b12b6175403283d507a20f4c1d785f305ce23448bf91b51d76050c0a980bf0a760bfc43280830f4e130426484cd129202ac08a42e7869e022c4ad85d5017a1b3426a82e6838724741a7808b12b601944b187710f2a0e3c0e1834d0e5a24d40ad833b074e4734497837506520a221a7c08b12b6084e2e08213129d0d362ef83d507a21cc48cc89d6861f13342ff42ff819a0bfa183d2b905c60bfe065802084e30f541e8827085e70a941c68d45231d08fe1e783d507a6170411f406580ca2402173c3d107a612fc42385fe85c70334957413987aa0f4c0d78fcc80cb01944a78139040d070e2ea83d507a24cd40eb87a506aa4a620bec35f246504e609c814b123a053449a83a700ca253c0be85d50a52070a10fc3d507a6180410f887f069e0d3440741c3828645fc0e189630ee21e5410983cf07aa0f441e98fcd1a2a346468f844312550b5e1c78ca5103e0b5642d82cb89aa1662143c3750656087e1ea83d310020d541ab8fcc827305f4032813884130b9c179413984120f441ea85d50a761e94441894f24f224f409c89631066084e2e19383129104e648e81390b71082610f894f040f49e449e417d8116256a032c08b12b60a1c10380650a0614a410440658b82177c3b885030a52188c1e783d50c3e186c31083d107a60abc0eb821310a61444287812902fe05f47e687810e1e228c450889711221a9c1658065082e1a1416a8443088e111471e42d585aa38c422c8e3285ab116c22e908a80cb022c1e8859700ca4234718803d24bd01960328e411c7e45d4002925e80cb01949b685568597022c1e783d10596165c83d90671c5201948ba42cb879e187c30d83d1082e1a1416590671c52)) (q (ReplayFast.packedGroup 6 0xda00ac2ad0e960e9419a8015239a0b7491e91388c9b22648bb46498e461a343b7464387120e2c51a4639846200da31aca4b09ae293230fc67f0ce611ba2bdc5f70c3d13062bd871709ee1df431a80a70812194a09fcd69027d0eb65768af107c22bba0b5c90d16bd04fe09f816b140907462eb8473099a13020b5c16b027e07441ba89fb075a18ce44588210c750eb62eb936104ae104450441d1827e4d844868a1103d210444ff82eb141105ae09f816b142e4d840e88a47004618e20e8c411052229041d684cd146606ee064933c82d704fc9b0890d148e07a42088a3305d6290209fc51f027e18cc0e8857f0bae13545a08aeb0b82030c09983bd0c4206ec5a3887f0726050c2f790e302d62cba0e8c13f09aa24345a381d103d22c42320c66d106d18de14f88d682d71d346ba86370aa903be0b580ee8c7f170c599413f89aa18fc09f83750bae19042e0851f15e2327432146418bae149c301888b104214ec574913115ee07440f48ae4827f19042df85c30b820e1409f81d10a3e190e0f48b16827f24342f881b116be04fc5ac46418c7e0ef444588210a76243495e8b3b03a207a4587463f8c7e2b9c29385c30b822c949768b268c7f243459681d10c7b07a458646378d9a100c26246338c662814319863709a2281a31bc6330c6e4d842ed86031116208450083750c770ca496a46378c6618da31cc1e9146518de9b08a0113f6175c301888b104214ec9bd46358af613dc2e783850e3e1e4c89090d121e903a62bd84f70bde1d0c0748965218a153a319c4d50bee104430d45538b822d020b0c5530a9e0584409462f8bb24d1201cc22d007118b609d80271de10bee26d82fa8c4b2e8c2b58a848c47188c312841d1d2118967cc84371bc9188e7c38f8d0856378a013c027141518862ed933a8573188415c91728c4318bc31a91728c3f135430dc4ed1f4d01ce03981948c170c744004607871e21fc445886f10420a2210ac335042916de26689f68b4b175c400459b8b5647122c4c69f006d16161c789808097024402543dd9c7234d41ee90648aeb0e3c2b9c39926ed152e2a58ac3063a2ae22b8c68b0d1e00da2abc56f0ad631ea2a5c3250656309a15cc2b91a6d151e2768ce889fb13ec38341638e5a251200bc01709fa47fa00ac163002906d61ba81b48a770dd42a545318d86434a263c5c1098d14b620185548a4715ac7d74521864a200228cc32b0ad62002284c5c10b862e9a263c5c3190112ae2668a5e87530e5c06483a888cb0e641d444499fda037c361837f1ad20f1c216c36722810bee2ed87ab11fd0a2e17d910b014a0a2a105cae10ad63212100d1130401037e105842d2706458c06f442d8416495450684ab0a12131c506820b24aa09e428c844908ca2d5492a8279085a2bca28ccc63173a10b46384509841628342849255095712ac5a14509841617b426385cb1686065c50692550b96146430685910a111466506925509ce142624e8b5504f212845948a7716c62d34195838f1a8e10d2263ca0d0416495413c80b9138a131c10592550b9602f430e919688cb320c5d88bed0142133c6b243e7a14a0dd41958cba84830c941958c228417082c5b041e9870a1b0c0f48fec84172834105824108221fec1b9838308ca0f9c5a187950a11115615289e887cf2bcc1f3845516860e342ed81bf0f2a429440b83b516c62ca418e8517843a2cda257c79516c511965a18795095d09061058a0d16861e5423280b904f20904263850996c6140636d8cff253616a41f587410e76129c271c0672599131e50680dd082f1154727424184162d0c3ca82410e662d8a120c20b16861e545b180bd0d9a28345a1846507ce135410e841716aa2c1c58c822b0bae11cc120446584162d0c3ca8fbf0b52119494d8b6288cb28342638fbf0b523fb436180dd08aa3a946b48b63043a2d5422a843b09aa138c23289e915e5138e2418b2915e62cdc1f4831d0eaa3a6a269cd4f01d5131e7f68b630b7202f437e86d70da61c7401b44b5814227a224bc5c30ad20f842ff89b7092d082e5a18a0d054e3de200ccd0913420064815820a895f2d8c4d185b9017a1bf436b86d30d8e00da255c2a5160d129e075937e894702e413c8e7289430dd45944105817a16e4363873b0209126e0948190890f0cd48e344798b862d52233c88b06ea15ca231c6810e9d0f9e1f3846288cb2d0c14f8b1888c72ee414f8bd488bf1cb4663445d999e44b222dc3e10929105e1c5841680cb0d0c8a540038006019222cc5a523cd0be60f7827705f21b3439689b288ab030c0628b7e84f32d540508b06841308240dc872d0fa642944c987ed102e1b3413c4209871a0c940a481b90fa61f4485287ed1006205c104442d899e030c216445199ba1f4c3d391a4889f02e4732444d81223f8a07dc09f00f2134c07d444b8d9a04f2224c38f071a2ec2223c4ff16c501960328624888b01948c5400380ca000a221c0650f3510ee1c6838b16fd10d603c9308885b1f04654441f88ce19fc43c40f7856603da20bc38917fd0d2e1c5887f11161f9c4108279869609e220ac5c308270a940d343ff8f2a0ff626a81d087e70c9466943ed854a13540d343e7854a289a1eac14910ed0f4e060839700ee0a7434943d1853a0a8c5dc43cf8b2649621e5c5cb032d0ea636884cd2451099e3e787d10f42) (q (ReplayFast.packedGroup 6 0xe2c1c78c1a898f13342688c5a870f133409f43038e421c5c25287650e8e019a134c13f099a2cfa0ddc4cd158904fe0dd83030f2a09a458e8269027e44c4148835d070e485c99c8a6915ca131c312c56b162d131e43b8149161d0c0e5888269837604fc181879504d2131c0eb879518d9131e1348af703ae131c31743e98f2a29ea134c5ef04d21d0c148835d242e18949a8862f0ad60fa45a9462f8bb60cc2312c7430bde0fa4539426994ca1d0c148835d242e09a42ad856f0c4a1a44317876484d30a441ae92170f061b3489881f10276175c28485ff15e2222c410887f21c60e2c5738aef15d21bbc195837502520aac1da8cdb19ae09a2222c5d70bfd0c0e09f84450d32176c18181d726aa31842b58330860704fc222869906060dc463385c30bb644b4852887f03ae296c2ff43038d320e5c09f844522620a441ae921726aa1a94620830318c11a963a185ef07d11a6609f8aea8c5f1c743a6444595062b142228371159911162f78a830e860fa2173c66b0ee220fc0d78473018e1b3c40686fb0e6e0f8c453925b0d4a11120dec32b06ea352a0ddc2e70d320e342ed81bb037a1be4301887f111642944108b1d14d218bc6c38ca50e5a2c345878721066a3e9c25286e90ecd1be62e18b148d3306ec09f8ae485cf2c440ddc1bd027e06ec173802303ae1422173c1d7098d06ee34c81bd027e06ec1738af68d3306f409f86990b862e640118c668d3306f434c813f25520f0430143e387ca0f8c0014073824601ca34cc13f037a4aa4301887f117213fc5cf465580462b62175c5c305d506f63a481bd0caa2a8c898829117fa0d740a4921726721be232ac1bd0e9219543c691310f061b3434c8791055e2f323c8c5db225e05243e986f90f4e167491146999ea62a5a0dec6550e92176c2e1860310fe42940de87b50f2244c458741bd8f2219543a4838d0bb6170c301887f214a06f40a1888b1042438c2f7874322621e0c54e86cd0a7611cc54d84bf21f2100c34c47918e92170c0dd86548e9304fc5728655027e1e347bc829715c5195609f8655180a2ddc2ed8a9f0b86180c43f90a5225e44c45fc4655a2622cfc09f86550bae170c301887f214a1d248978aea8f1b3fb46a7874d8e2619923a4d12d172119565628a830b8615661cb865484d73b2480e826b209109a6134880a84af170c2e08ad482d705ac0948b2c842b0a6c655413f8ab2243412b8795163a156412b8795121a2d642ac8257121a1e5409f82148a2b17fc3e18728842b170c1c585d714f6075c6368b0b0bfe0ddc14b888b10420ed4192832b16760854596413f8f2a04fc2eb84c18b86147c53d8fed0d8635a43a287090aae17fc440885516be2cb45a881290a290fbe1c5874884af24342ac85f104ae2c541f78b03069a2d621f7ca7307162d6436884ff12ea23149a88821194a13045924257921a15641f785c30e9a175c12b888b104229a457c8b1d06ee0e3c4c08289161a0c9410a8b0e8e9b0e2c2e185d705d6095c445882116161d2614b918e87df170c48685590bae095c44588210e9229a46b48b1d07de2c323a4c5c30bae095c445882107160bac53d8ca51ad22cb2394c0a10532441a2accb3f162224342e18a6f0be2075c5a08b470ad6175c239877107321b442ff887f1102220c45c90e30f961e2437784bf0e5a02fc20182a9165e1ca4590813b02520c840c88143223a15642aa835d09de16ac3d78ce310191d162748e188e830ddc4e14729894a35a438b87210d421aec358806715fe0754343822b0eca15fc59e829503de0f8413ac27524b620543f7448f891e13fa38dc48f0f0d1c669b48c0c8e1f133452a46fd8e2e1c8c01b46dd9dc23da47b882631edd1b56991915886df009436a836e8cef1bd437886871a7e1b7437043d5a5a60d9c1be92f2811b4a3c04643038ad60f52180c83106060c042aa408d8552431c04641f783ee494c33b86ec8def0a748ad46ef8bae490236ec2311a0911ae012846b0dab1a8465c46a78b5245ea34cc5ab0ab102361548d8501191a4e0948a688d1704fc049868b0ec23fb2345c13f0d16024a347cb510ad22d7a345cd4f027e0df419f86851d8a1b0c7f685ab0b524504389875f0a9e08c401b867b0dd91a1639e8684859f06b4167846c8d0b1d1c3aa80a70eed1a0e0628bda831b47442a74183830636ea0bbc1771b7637840c68de88cfb1bbc7cb4673a1ce455c2aa466d8bb6406447f4573954a15a4550413f8ae6281409f85731a9e3fb438986650f2a28422d6c821076915ce3398d69082207a433e8573167e2bac1b88b108ae7104433984d50cfa17647df85ad0b5216ac6b481e91fda353c361851f0cda160c0ae8db7258a154439681d50ae6100c118869f0d9a1e2446087a7098a12fc0628473180919b609d92bd14de2d045978b21064219b233ecd4f1fda1c4c3328673168d0806094856b040217fa339c13f0f2a35a46a78fed03d21c4c332867301ba2bdc58e80c311bd19ce09f8d4f1fda1c4c3328fbf0b5216ac6b481e90822147c3ca86730b060574962855108062cb41ba9373163a2d6459d829f018a0c741da8d1703a119ce09d92bd0a962cb453d816b0cdb04a42b58ee30ec23baa332c139011600da330c56f10ed196e2b581290bfe0b0c3fe888a87d311cc06483e88cab0324310403d807a11ba329c6ed0d0e) (ReplayFast.packedGroup 6 0x9c09d8e5282a31a940a3c795140905161c7810c824f1bf44fd40a39406028457e40358db2054200ac03d002a4a8c330803515d601d63ca8af6806b176c01e92a30b861a5c0d9879503ae31b45af830f12be2c2c1c685db0a5221fc440836d214a0b943a58605037e00ac0a18147028a1cd40638487114e110c596812703b60f940518075006906ce2ed803d0b8606cc0eb8b410ad60c3a0d9c5db035e4a8c2e1887f1106429487187cb225e2cbc5a3874b0ee2489c01581430f02121c59081d708e6133425f832d1682203c09484f31f1e190200ac03d0cc21a5c0d98aeb0d324a8c445882115ee16145718ae706ee0a2419281d707061c8400a8ae88367176c14292a30bb621fc44590a5104244bc173860502863de40d982a115f906ce1c68ca50e961d3498991c703651d3618d833525aa1c061bb8afa85cf176c43f90a5225e220445c92a30b8614a45a38ca9244e4a3463e8147028a2bfc49c84cd05ce075c5a0469783d200f2342c37715c506ce5a381b316591986918803c8c5f133443b4625a4da2b9c1bf81e924f22b8c09d8af12622153e09481d91df50eb61bf927923f24c441cd85db0b8613341428621104621fc05f86cd097a4294146890f225e437c1d68b1f03b23fca1b6c87f214a44bc59d41dd872207bc99940e9817e1192046c4c90de900f607488f3011a03a401e8aa31836176493c921d182e2fcc2b59279182e25e48fc8b7b20362ff201ec0e9011a487401e8aab17ee49e460f856b12f247e45c18c030bb6406a01ec08d007a29a426685d901d249e434585c3011a077431285fe83bb22143df89ff193e2be201ec0e9243a49e4046803d12f247e453484010bb2170c1b685ff09ae2de45fd816703ba2fc21b6c87f214a2c3c6c38ae4811b023439b80e8811b03a4479808d16b20db4345808d01d218bc3308c9b014205ae90e927914f60dfc05c8af7165a04ec0b5854e8a2b136c2eb85148cc302341b68a108a9f4c442a7462f8d162c2a0bec17d0cbd0db634b808d16b203a48ca80e912f2023401e8af724f209bc1b6862f09ae2b4a1b6c3970bb649e4137921d06da05242fc8c31203631ea1b6d1f906d90e8614a930e86db176c266912d06da4294366887f121e17fc2b78c4a86db176c803408d81d20db4342921d0e9a49e4330870106fe1a2c09d931114e62bbc1d0808d164a2ccc5a9812903de076477947018d162c0a330c68b0bb21e3433087010ad61e4426a866c8f23290480d8a4c8cc306bc4fb8abd1562198466e478d952e2f345f08bc30f0715ac80d474da3f203a2342c36d0efe03a44bc91f9243a063401e8685152e2a1c55e8ab1035e02743e7912c8d0b25e457792790d0a063490e91f90bb21c04387cb2520362cca380c1af17c231346198d870cc302743e7465b852a004a2fcc4d70cc110d62b789370869166e4fe84db0b35151e26b84db14510eb657e8ae3160a2bec387901a86db03a490e836d0d160eb44f5930514cd0eb607483ad06da49e4266813b0d16176407485f70a8e166c98285b79402280c505837905560c840ec865a8b3727f4582820115f5153e0ec8e548a8f05b415483390b36369c2bf8546875b0db434580e90bb248741d685a30bf2153a2d1c4db0b6d0eb6074837f06da48cc3459279075a15fc34885a28bf30dc498289fa8b471a2c1bf809306024c4489f436d81d249e42ec877f12f247e40c6921d007a0eb4266836d14c9153e1b68a7c875b133421685d90bfe220442a84730da225445718ae7075a2bc45748129013a168c288403d8afe00f2216c56f0ad60dc45d1418d86fe3fb43618d690e8a10b47f687131d8a16a42d58d4f1ad20dfc1e192f30bf21d84118854f031a19ec01b409d87321dc4996409b86fe17c41d081b109ee44ec2e7877b0ef216f4358847b0136027415487008e87075c9a8473f8732277a39bd27926a11c3e580856f14cd1bf673986fb81422b8a344c87f21c617ba2cdc74b0672239c456457396764e1453d455786ca33e20c6cec5218216ac2d4818d0b3510062b9856f0ad63042137c55715a615a456e426da25a2bda0a8c6890de50506827826f04da3b2c9159020807b49e434884e90e8a243c35d85450282054401e84008ddf1a9473946d393fe028457c46a599ea284234cc5d705091a5e47980e88d0b15bc830465589aa1c3a2fcc3850d090a261c7828886030c046c145ef899a1bba298c55d132101be1ca806e8a270e1429841e99ad207a2224c68b0891084e39f821288d7038c235428186ee0a02284c3af1a45050634b8140870f0e3462f40b78aba02da134c5650a2501be0a6806e816b0eac05a413f8bc2266a044c0bf011103a61c3813f0a1209a42f785f90bf61e542688acf18ee2434074913103e22e846398c47203630ba2f7c387027e142413484d10bae2b3c60785ef174244b401190a518ee21fc074895d18e517be607890d18ee13fc462821590420852284c2690a121e541c385ef16b114261c3873704d215fc34881d7060617bc34c85090df619545514509950e2dec2848ba70d4a2eaa2f7c6910afe17bc3a1878b0eca1db489881390da61bf41a247498f2a12ae26a84aa8e6f0e1c134890d0e6e1d1e3ca8b588e6f29cc48686990afe075c34883030df74d442eb86fb06560dd4400856b16a51bee6198bf3186e1a962b589de8d33)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47401e80e304d71ccc56f411d823a168c502411d824e005401e811d1686170c2ea85650c0221fc87185d50e662c442dc80bd0d9a11cc26685ef097e02fc2028305167a0c34274826a823b148c09340998be60ebc75d917f236a06c41bf862b1926026408e4523a36a02fc2f9911f0d9a148a01ec127002a168c2e18b430a0200f22d1d195024d1566594812916b5128e43f90a515e626ac59b43b990fe42941dc4461899a15621e0c7e907222c421dcd12d15e500f6575803d16210df62ed83c1050909ee9838b40842b0ddc1ba8bc882832dcc1f78b82824f049c00a81410762038c06f84db0cd2222c410800c828300540938141042a170c5b185d50aca1804445882116160a8465542158b8608546b48b630baa159413d8389167508562e1837d055a2d8c2ea85650c0221fc8529329042a2bdc6af8b1c842b0854300437d8b860df45b185d50aca180443f90a526522c745088af701a202a21bec5c307162d8c2ea856504f718044458821194a2cb2006c32f001905060a0812704f60df42e185651066222c41089450e620e3c1dc897315f90ee615685c30aca25143968383066a1c8491e82db23761d9a1bec27b024e00542ec85c306fa0e3c4b98b0686fb205c40f88b910b614ac419895d0e5a156c0058b5a84f735a40a0c127028206a444588210b0a170c26d841315f606a444588210b0a18f40d48215842a222a0a0c1270b86005413d837d0aca05041dc8833111620841c7897314450ee628f862c8283170c2b2838f249e17dc0a085c30aca20cc4458821071e0cbc38083b882831b3436181e90a3e1d14376859702822c321becb2904f717642c2881f10b60a120c9c3750542076436f83590585049e0c9827b024e02e4502889d15fd064e00a827b024e037c2b285f7140a136c1c28d690d86147c09d8faf1f4e1ddc778859708c21d846f881891f09049e13d8127032602e437741938b862844224856509b617542ff88830f964c54049831b00ee064c0a68b3a84d304a4134412784f625e42e18015094615ec1be80b9024d0df600a84a306fa170c2ec85650c0221fc45c92330b45128e50684490945166e93289d68ae713342474533899a1cc405b43e581a246844e943ad93ae13fc587427b8b86005413d83ad25762d1c5a1859b0aca180443f8881107e15cc57f90e311721dc42e18473099a0f94366853287cb13344a5890f06c22cf490b83e507c22d022b9d0e3117203441d587710b8643bc3668473099a14ce3c38915097e0d54299880e875b00544bc85c326b20eb42b2860110fe22e48fc86250b4615ca1d6d24b24da2bcc1d68b628a43084c033427b8b86005413d8979168e2d0c58885650e7d09ee2e193590b3614842b291f90c0221fc45c827b0b4715ec4eb8ae88b372d1c5a18aeb0af70e6c4f2452195e62d8c1b88b1889f722e4901800a8977427c24dc00b08cf1aec358808e85531db418983110d0e344a13dc57315ed00f61cb89e4802b005401e8a7283b71d1401a802d0d76019c0ea87130ec900f600a803d0552076c3ca92a316b1076e154827b002a28243458b03054a076c1798aef257a2ccc1c485d709aa1d0c89442c5902e42946a1427b802a00f413d92a30e8e0aa600a8661167d09ee01e80150cc21d0c95181e903ae09ec06882a9167e076c5ac8b53166617641c7856b0a4109ee0eb803d03d24a8c00a8661167e076c5778b5916a6176c25d895d166621fc13d888a83b70ddc581417d96a615ac38740158cc20054162803d2546119c0b5c7490ca9005601e92a3002a29ec00a8661058a1e545374015807a119c00a816b02fa076c34592a3002d076e9518a1082fb075c0b582c508ce00540a380a10f2a1a2c2fb80b91cd213b42bf8e6b0ad62d020b5c01508ce1a2c01e92a31616119c0ed82c4802f028405c8d29168d0056233868b002a00f495181b70936005c352816a802f126c233868b002a00f405c85c30bb2005c1bf817d24da4c442db80a109f617fc2b588f7164d13ee44287bf193d026e366809a893700f4233868b25462c2c233868b002a00f42e185d9002e13ea181c32109350b1618184670b46005448684670606170c162859b0af5141615285048b3729ec20989ea8af7119c345830314cd0b1618182c48a47175c34482848a0b0e248944303899a119c34580b90606075c739857b014215fc2918b048607119c2fb81d71f4e18b427686910afe0c0a27dd26d0b35026e4e786f0802f17c40d885cf01364a44358801682fb0ce40be4467802a17c4333803c88ab222c1c4832519810f962e1925b10ea1a8412186ed0eee1d7482740ad88ce0a1200ac015015a2992173c6590cba466a056c03d2546005405683e513f21a2c54c80a108aa0b9c5664455802a02b41f289f90d162a6405091f915860a8c1c989e887cb0f943ca8015058b198453740ad802a29ec1f28795002a00f40f48a6f099a00f493685c30bb602b42ff8a6706fe49e49888a6b14ea15a40ec895314e102b63b881af10fe22043fa926d14ce29ac1bf927923f20de48a58a7514da0c6c0ec82ab058a0b0c28280ac888713ec98543e5802a19841f2868b0b46176c2e186031116208453389eb124229ba1f2c01514f6133401e839b0b86208c31086cd121e02fc14687cd097a3e7a1b6c2a3015d0b9e1c6845483b71a2c3ca8afe8367) (ReplayFast.packedGroup 6 0x172c0c7921914d229bc216829714cd117e1c5831d055612cc1e041fb852e0c7415581fa88ab44b418e83d0886b0a5c02e442d94d629b4532805d14ed105e18e8a6c848324ac120440188f61bfa187ce111d16339a186cf0b2076413c2dd9050848319ec3e6828c83bf27ac0508a6682fb205c1e0413f824e054400b801516aa2cfc2ea81f10a02059408e821d164a2c540be8b0316662bbc14b814d08be16e2093d19502a1043e0ef85fe81330c3404c83830482054400b813f0baa43e490b85b90b7e1cb4093887f10be2ccc0878b52813309040a88017002a0c3404c85b90e5a2d545928b33167e053429d92c310e50c36120801502e6005c5aa8f3704d305340a58b94848308740a8c017002a0544120847926a22d6489d8795164a1614697881f1666216c334826f09a22d22120c151002e1d1c0a88017002a2d545ac8565024e0e3c4a2888b0e6220845998ca5164a072e6b4827a82a3054400b8979167d0646119802082a3005c0a88191243a2e620c8c151027e159400b814b1ad244ec13d921d18c231042788c6707261cc435a4151802e2bbc00a9359002e2cfc93c91f902f904fe00a801716a9043e0a68d9280e70cac1ba83b4802f005c0a885c3002a08740f8850100e617542b2811d021e16e4396830f10fe222c3ff8821027e06445868401163d064619583c1271e0c3209fcafb271e2bf2087c5c3099a15942ea813f0bfe2b945738ae311160e2c14b832b06ea16b2039c1f102ca04ec10e83b10ab2090401ec3451dc5005e2668015007a054425785650baa1e542e185ff11162084134801704f62c2c59d8377064a0e2401ac2a10769005e0a8803d0f2a005420b84af0aca170c2ea85ff04d20ec44458821085a2cb4585832b006a005c5084035875615942e185d50bfe220c3e5888110aa20fc068807316be13c4094851103220f840a1814d16a2072c59d84e90e8a00d42d8852080e7170c2e7909f0e3e485c35086bb06c2326492d828f11da027c1ef86e509f2043c0398524885b10b413d8b0b1676100458e442d965a2c742168b0a84d3005401e8151095e17543ca8fed0982147c6b4870904d1105e2668416885b0cac1e04417802a00f40a887950b862d8c09f8af688030c941e043f3817e48221e8d0a707830ddc1c589a883bf168443f4099a5ae02620a8c1df02a225e42dc872d0e66170c00a8d9703e205946348b430baa13342ff887f0ffe2cbc590814d0781077e00a81510b8646545a185d50aca14040ef43b9829a052c5c84331899a0cc2100c2952265077e187887f214a2bac33a8397162106ce0f78f4c832b08ac3f9415183be0054100897925760ee40a8913b04f615942e18b4716822cbc398814d1b261e94441830e82a30ee42b2801503be08044bc92bb007a170c0ca80b902a217fc44287bf140a327c57f415189ae136c52981510366162c73541958772005401e81df040225e495d8b47099a15942e185ff11061f2c442883b10fe217c8718b2115fe076419681951eaa49fc8f986f4832b13a459e840500fa11cc25f8441032a1e041ef83e1024614e45a084ef0b9e3bb21dcc015040225e45a1433583b209e61968ef68403077c00a935904022d1c5a1827902e62bac2b2814b1e622cbc398802b0eb60c9c796427995d609ec2b287710b8606bc0a5839b116a17e443b87cf0fae215413c427b87061c842528335055a33e213ccb3d164209bc13d8b4084df427c2c5849a840300549ac820124f247e490e826f07e62bda137d3591762321462b87831875080693c837f002a09bc918923302e609e410092610e420cfc181c557094908062e183b913f62bc457384db040109e605c85c3141a136c13c83d11cba39a421a8b93182a105a137d279007a00548fc921d04de15941dc8af115d22b9c0a6806f0f920c0a1dcc5650b8606bc0a5839b116a21dc3e787d10fae215440187a507722c7c593873103f90ee63b8806f166a09ee278812908fe169a137d1f902e649e409d8af324f215648fc84a304de17ec2b7856b18f2314c27481491da909be2e1830e83bf077c2e180151fda147c6b4870925ae4aec6348b43099a17fc44085c31642215413d426984d2136c508426996be09a459641df802a077c13742b986ce4bca0efc5c303be2bac5a385650b8611520efc56503d235a47df85cf26b24c5400484c90bfe21fc85287ff10be0ae40ef8af6857322d45748731029a01bc6c98b8a80134c547f6871303d235a47df85af0b520e1436181a30dea35b497986770ce20d9c00482b884df1b0c7df85cf1ad204ec0f493590bee11242ac8745047e165c137848507722c62137c401085a09ba242c5c31e4a3c5c24285fe88ab052c1cd862e87e715942e1814b099a21dc1c98b3a83bf44bc6708674824f17544de403d824e077c01e85c3002a134c1bb83f31b2e11542ea85650c02222c41083ef1afa0c3222acb370bae115414243f3802a049c01e81df09a6170c1f985d50aca180443f888b214a208499483ef0a022b921f9c37715e6175c1c683f30a2d134e2e18b070baa1334142813f10fe222c57187ff1042365c2dc8afd0e5a0c941c4814d21b235f2186c733060b365c58741df823a049a04bc041012d04760458fbf1fda16a46a784d30e261e2c36b8036807f03c439186bf0d1a198c65181df007e0004910403d824e)) (q (ReplayFast.packedGroup 6 0x5ec0388c34817705f491d80bb0476064c3fd808b06be0d7495980eb230a2d9458d8b3904962d82075c33b0cad02ee1bc817d247603ac3b8823b0ba21b040c9931d0eea1c2405d8575230a07ec6218c0b055608ac0ec922e83f72bd40fd8b1a817708ec36087fb06ba0d7c0c980eb02fa48ec5a284e501760a8419d8af516360764115832901921b445ed8eb11fca1cb46bc40eb84762d94045c5d10d821dd438987fb06ba1b1c04580eb1f0200da11dc17d24762d140be817b038301c45ab40bb83d64cba042d143017602146a6417d96122cac0be897908aa46549c080f916ca07041bf92151635070698e809d08bd05f65848b2b168a08ec0be8a7906560afc0eb8165242e0d8459c82ab16c22d94398915503821b3414b894b16350afe0be8a79068a0cac1b4423b968a05f4676835b0a02064c07c832b08aa08ec0eb8b6515ea0afc5b0423b85560cac98e813b25d60cfc66d8b650476117e3e78d8715e908ee1bc87f504761e8222ac17d16710fee35886bb00ce0754221435ba63a0d6c1fd931d03ae2a2c0b98cf31672117c58d43fb867e0a5c58d435b86b62aa414b8d1086d304ec9758ee282fb47e40be425396ae132c5a7417d968a05f458441938ba21b0427286c704a61dd20becb2b14f20cac0c98a7902fa03441f5813b25d60a840ec83691dea07ac93f916923e644dc77f87451e0a395c7818dbf092210dc63a43eb874a427c90b86b10d76358c1b0808f0e2a23b20beca79054205f20c9c19316890f9e77b87611df1064e5848a79065e064c59543698ba21b0427293830eea1bd409d92eb0ebe3bf20c9c2a1043a064c03983c106d1064e0c986c72706079409d83e6832720643ef82a103b2064c84f86a10dbe08ac58d419383b2206c3e588190fea1f7c356813b25d62c6c5ab8b5d032608ac7c78247169e123424884e9123e3c520bec33f03ae05f21f3d2eb1c910cfe09d92eb1dc10c0e19f837f24c21c8418143e5984207bc62c417d82fa2bd21b4c38f18410d6e5608aa908be2ada186d27b22c1086619590cd00e507065958b6104322ce20bec38d16562d841f38674819f01c407c86c31f7e16a428f8745047e047458d8b5d169e2d941f084cb08e6033c57a90b7167207bc0fb829b2005033e2f1836880e303e4038835b019e140459c8b6516561dc41a08721094a43e4108913b222e16fc8828b6116ba2d3c2ef84f107c209042398405242635ec43140cf857603e4038850106b62c245b28b3903b2033c57a889f13a60eac1f28b6102b20a841b08731242e4c440be83fb08cd033e1ad807101f20fac15d81d9054207040eb858302fa0c341fd8455019e126c6fa8fd708ce1e0425b8fdb1faa22c4409869110b9126e2c191f7191648048f9927f034a1d943a2854d1b462d3a233cfdd0eb222bc42e43fb96ba020c043913707f62d3c1f08fd288ab042c089916909d237d47eb8b4f23ba4e4a186cfdf23ee322c8f9830c83832ce415d8b610e62053c439880710061f5445f81c1262e02fc366828d0c2a209425e8fd487d714045b2404d81160fac94d85a900990d6e07c833b08b609ec0becb0916ba2cac0ec82a106523f448fb8c8b24023bf4813850d206101c658d80f900e205f41ad439f83ba42b498b435b96122ce414b8b2b07060d043909217222e2d745a782df07c20c8c813417d82fa2c22167c2ab0ee21e8c1ad87811006491a0bec07101f21154115829716ca0b3c1cf8b3905560c740f78c5502f90e7e115829706ea0e2c59c8af5063a07bc3a0848b102e2d843f38d51256d0b3e5b281fb835e07ec59c407181f20e7c584838b08aa0a5c1158b6515ea0b8c85b815b2572174c05f8bdb08e61b44396920906760c542658071169e4b7c0438cf70b2a0b3a1cfc45516120e7c5b2445b8676427c233925688ab2c6c584821d08aa07c4595445596720c7414b84550782116c57a445588aa2ce21e8c3d12259022685b92b90ba60222245c38f216904b665f858f0682021c85c4021825a04c40104489818a030c53f448594ca053c5364479876e116e40b87e70ffe1422091c5dd253d04860918120889f171423984cb08b509ce2ee8473099626b207cca7924aa03e2125c6d10556454a0c7ca6d0e6229da07cc18f14f248c45398273089e03e44bc8a7d049629fa07ccc890d4229a41cd85e703be03e45334273a48a024c3b08c8c84974c144f540f9845627ac06082991a4e1f3c3e987df0f7e1fb412580f9040609ca227d24d14f5063e53c9255031d10b61948a6a851f0e2c14d83230769063e53c818f14e629bc533828f085a0a944f5442d851e10b2206d325272d0a3e539828f14dd0906120840c851f299c227920f0b964864532849d14d60ca453b849d14d6179c0d7838f0ee20ddc27582bf14da0e9415081d9076a205c40c8821214a22e487187df244e32a405f8473051e1b343c485370a6a12fc2d3848b091202ba147c6f1051e1a8411486de857f0aac15f444f938a29ea0c7c18f14e629a453389eb089e4c1453d444f94e611e454a8a9f13ea028414c844e88f311e454789f1266e0284227447984d611e223fc473018a133c2ee920888f311e453e89ef0182037405c81df1c9d11e614b842d8172077c732418f94f201fc53c818f14ca29a424e842d15722abc1cf8a90885b29bc14d8375072e0ca46a9418f893a) (ReplayFast.packedGroup 6 0x25e45904001806a00041a0879f01e221f4346864922fe06746d44001806a036c17f803f06f645fc0a191b5017e0ebc2f98ebb057e2a5448680f11b2e02f4564872315760fd40ba86cd0b72000408f872d03ba1fac3f787a5108607f42f78ac7158a17341fb8524857f0afc09f435b853208ac2eb80c509aa458490487ef0b3a092a17fc26b006b036c17f835b201200d216dc473052a4822129c4d1167900d616d8b2f006a2d0c5a383410da24c5c45f87a504a61c845a0911724262cf21adc2ff01b638841a08a050e421abc89d9117167e2d046b48b3d05be2bfc05c8a5d07c20284740434ba692218219fc55d0ac6317217fce2101b629bc169c6af02a107863578098825b15942ae8adc81b7036c0968b0c81b704b406d81e122fe050c8da80bf1d3a022c05e85b90d9a1cb45928b290bde059442582d3164d093e8bf91b50196041c0418153075e17cc75d80ab1281078609681fb03c2036c096824f165a175c27f86d11182230c3f6885b164a170c23284cd017e17f495c82ff15f6147c19ecb290aba2c9a17fc1dd163d0bd627482f4849f4adc59680e91649036e09680db027e29aa06dc24f057e036a127c12d03c2054453541e1825a07ec0968b2d069a104457d412d849e036c35782ff066e1be416d812d03c22c6458a8b0f162e2c742ea855d0f2a166a19bc13f14d10bfe01a801485eb021c6b541e1875e17cc0f04253826a0e0412942e9852e44a216dc3a7055a0ccc32b424f83e2093a0f0d1b522fe3aec0658021020e03c41a081e0857f1394078868d0d7a1bd2127cd69049e0e0c15f879522761fec5ac8b5f0e420d0488b82df16a20f841d942bf849e0afc3578b0b16b20a5c3908341026a445c5af82df1ff22d4215fc6af069a0afa127c24f0f2a0e0c3fd813f0475093e12786af013229ea127c27b0d5e026400a8a6714da29dc1bb824e85a71e940fe40358b0600d215fc2eb16050ae634c8b58806b00d4098803502ba020c0d2428d952e0bac54c4275a6a22d4c5af82b91609095642d85fe849f0a6c191848a81b7036c12782551ad228ca12ac0db049e35a4208811d14820bac523424f81b6093c6b48b0c849f11246b483ff04a9036e06d83b104ea093c519827b03e208449b08643146a28fc89d80df0e621e5451d855d0c9d093e13a80db14020ec41a0872126c227f413d81f10d5e084488b8377142244ec06f879507160ec41278297146228ac51285470e62185a13ac0db04ea0a3458642b989b6104a146c3410e422be40f886af222e2c7437c92ab082509d606d83b104ea0a343ca82b901be09565968d9702ca02f42dc808b163e2c9c366872d26a2095215cc90d165909562ae8254856315742ff428d853e3de213ac3b106821c8413a879521f244ec25285d10d42084406f85d503e22d7c5ac828d222e136c050849716a10a365f28be9222e136c352849717bd09d60f883b10422037c13a82778b7e43e213ac5d50e420d0414f838b04f61abc88b93630c0644a443f83771172096658589d715f9095606284d5053e055c43f834b0fce1684174827684a70d042c78725174a48fc3b4876f05624942127c5d50776449c40b855d117229844eb8a4e8497216c0ab41c1a24e136c2ae8c8081b7036c0e08795047609ac55c423b83e229ea0e0c9eb14d635a499b8f7881b7036c1d885f71b2e04fc36086af27064af406f8565038207ee3ca8b2c83833ebc895859681b7036c09f86af270607043ca862c81b7036c0c68b0c81b7036c3ca818d038304fc0458b2c831b1abc09f415789aa111206dc29f027e1abc06d888b104242741f78411177d036e09f86af0762055c06d84d50cd105f69c18b2681b7037c22485f127061b042e8813b0ff63bc41ae816703923aec26f80db0d6e457c449401f803e1d020abc56f13cd02c627280b10d8a096419b415585560e4498084b0822b0e5c91a411189d24892084c4e926cd03ae272933081c349fc8f986ec819f055496c40819c3e388c2178e1a80e30d7c8d9404996e207645c6401397d6157c5f34009802610440044025870a02c436590d321a20cdc91b84e506d60d9c11791c100920b4c8db8025022a044443d808101c100961c2872b0efa0b6c350802504a900260098d69019e48c400980cf076201c40bd927923f204ec96b86c3023a06343a2800902e62a2c11f80eb25d615645fa8c25171a24b461e40eb8d860e1411c8ed11dba3b6476987990c8e231c44a86a90c321a542488edb1ca24bcc0fb86e7049e04243188ece819f2d14595807102f6004c1c2832b0d86147c3bb874502764bac11f8b5716ba2d3c2b683e11e2e1d84786407180261044009838501f201c419e82b9078d02ee41f844e80e32d1400981e9019e2d5a01ad2b702ae0bfa009c0130d5e2c24009921d16ae01c405d80eb072a00d400990f90b7e16a425286bb0d621a841c192170e422d145ae8667163608ac14b817d16c21c5c0ea80670d0e1d942bf8d1d169e0f8412986d104e905f619285df0e6205346c988691012347417a403580e202ec0758395168a2bd41bb83251b0e429440b803481d7004c13d8b388177004c07c833d03822d12038c01303e22d92026c04d0d020a32009cb0902fa48ec05d8c2b00e2064c3fd808b17ea0d7c1ae8c3d05421b440098b8d256603ac61c839f184901c60be923b1856))) (q (q (ReplayFast.packedGroup 6 0xf7c05585110566048205dc52901760eb45a383ef1639027e24f89d302a6056444f85d705fa03440af8021026a0e1c04f8b43166e02b45aa4479992e2c5a234caff192e2c4213dc37904f50bd62eb917f028646d405f8d0f05ea11a424f8b3e85eb45fc0a191b5017e0bd4234c55d099a11cc2fe887f21c6217c2618cc303f90bd60008375162a2c0c599827b852e0c7423c419f863a122a044c55d04f6067c17a83f504561b442328089052e2cfa1fac4cd16290bd63b8855d05ca17f443f80b70e5e123c8718b1503a211cc09184050c82341a13dcb59099a11cc2fe887f21c6070c201840505ea2d42074cb0301d22c1a089cb191626057404384e904ee06948fb8f54819b175c0668b330ae62c3a066c5d7033e15d40668112833f2c0c2b98af8822709ec08940cd8bae205c45c878512c21b4406641138aea17f443f88b90f0a123c066c72d163205747fe858321ce067a02ac5d707d200841c38b6302264adc959815d0ab615a4066835d0ce62d440438691262201521f4c021070e15742ea8113075a230c462885b104217f413d84cd160509ee2668379162a2cfc5998297063a0eda089cb5916162cec5a38b1d063a133413d8740813f175c9a8855d0226042c26484e9013e17f443f8881117220fc1cf89d71666113c598439f96b2113c5a84387964a0004596889f05fa2ca42998b1e860f15741e280de8607135450042e18676359c18a8313116207cc1af8acb006e1c746ab41ab82b606ac32b808305660c1a103c20703f903d607a92b284f744942fe427783b22be2111c5fd224615745a641358156088a05dc259160d018605d8880804309dc13d82bb01aa0d04010837b00021c8403085630aba44ec88b8ba280c30aec170813504f600841bd85d5000201843008141911620841f78aea826b07c413d82bb00420dec000806101aa0b845b58141026a2dba0a0c53110fe222c45c882102810b8691d80d484f709dc18182bb004201841cb80d506820dec294913b03e2087c13d872d05c215747ec839f029e2cba1c1ccaf214e0fba010c0d5026a0082199cbd30aba2f520b1c6a517c9008601080d506660e0457881630aba08445794163804203549438aeb068207c410f816315ed0cce1c180d5070e0d04390821104f61abc0f8821f0eee4d44396849b0d620ccc1cfc5db0c02251443f8b6308d22cea1c3c0d5250e084413d81f116860fd459743338ab61dbc3828cf8809b1b6c026937e843f0e0c39087790b561ddc3b38cfb043d0c8e2b8876a85b317641c7839e855b318c2ae8c608267149c0998b46841728140d6c38d12e50666152916682631bec8878b6c80bf053c1c3402181aa00840af834113a605640a982fd0756034402f81ad0262064202fc0d50042057c1a089d305fa0eac068819923420d8402f415f93a605640a982fd01a20eac041819080bf468416c810a804303541c1820b055a056c199815f1962457411981f30042017a105c20b0d5e1c8406a834107d2195488b8f8509aa0c8c31a43e98e4203541a085f7222e186a126c5c10a6213c48ce420ba50e03566b482bb01b6140406a86af027e0aec06d926d07d229ba06ad13b0576036c28086af027e095c00a80d50576036c9368487151a2b34570820b071a09340a7827b1585121e06a86af027e095c243827b002a123453b44878d5e005406a93590c0221fc45c813f0576036c0e48a651a820e6c1268c7d02861cb42438a6c841704b4105448d8aba1232258c3890b490fd66a08b4685c32d7c6a08b3483cf0e341c98aba8393005453b40d58576036c0f4913b0d5e005415d80db0392035406983ab07061c8413d8779094a16a435d81c707ea44e448581e705c1128e15d926d01b5072615d80db075607242d490f888e3170c539430f9c220c3c7458d5b1c9511be237847121be322c9ba42dd8aca0b720c1c17f03050b762ae856315a106460c8915885b30dac16c405f875606c439c805f05b9126e31486270e9d125e2ae8ad4891312248f6448d891a2a2206dd21d031a126c06d849b031a0dec0ee8001094644ec0f8838b1ad209ec24b848c8947077424d818d06f60004251913b1511128e298888b10420fbc6b48a7c8937063453744978b821574242824c891b2afc6a08adc88cf15a4247445fa39e00da1bdd21d06f511562ec84d1091d11162b583c787321b441ad437b83ba1abc1e38b43088a11541a087211ad207c488b8b070b860a5c5b1837b1699115600b8a76888b1abc1e38b5487ff04fc56b43f781322b5a1e3c6af042200521d9c02316b1050627f8140873f1a1489343818b822bc21bdc4d7034d0b4e2ae82d283bb2c34030c061247607721b4c56909ba17fa17fc39305a7053c43b42bfa4f22eda11dd279162d07766b480610002077457241098d2204220eec1dd03e2081658881e18f2a2c720eec21104f607c40ba8b18833b135c24b4175963a350458741278b822c5a08fd381024d0186586921d00c2063454f80db8f2a08ea030c1e114d1000606d800100c2047c91d8bee823f388458840618002047c2f98175033a383c0498a9b027e01842dc419d82ea047c00080db057e2a7a0bac26b023f000408f8e2115364e040a8411f8002036c5f782d3153d0186272911f0dae1c9c3ac806081d303a495b403f8d6e4e5a01ac205226e36a2000c0db0002) (ReplayFast.packedGroup 6 0x845738ae315de014c34c40ad8116001c5718af7069a064c5724055815a01549a8855b000e2bac2ed860110fe429408280ad00aa2cfc9a8800715d601345a3855b0bb6180443f8771035e2d0423981230b062d0a056c055016e02b41c693510bb6156c08540ad8ab64d442ed860111162084056802115f60fbc09040ad8ab602b205bc055000e156c09a8af115de054c2cc853109ae02da0a9cae3028201345724135a6a2156c05d412183ba01364c28361009904168968b1080ab022c02a40b795e6160457640558ab6001c05b80550aa64aa4300887f214a22e45a3822115d501562ad80b700aa041409085c116be2c1409a8145902e006a09ad0a511720882090c38d0bb6042e1ba83291001041600383810177001c5718af705420b6202ac55b000e0154056c38d0bb600845938afb165a170448b83770c0e241440080ad10fd02de05b80bb004203be57f84e501d64df205dc3750ab6166444588210c76156c2cc888b1042001c00f40b780422c842ad800700aa0e342ed85991116208443f8021164e2bec59685c106ee0fbc4008607015b077418d9313163d01560108ae6803f006c5714007803e127c00380ad01be075c02a40ad815a13540038105015a133450440ad815a04145818b0b0b86001c4fe923b00422bec57f8375026902b691d8007020a015401080b7015a0de42c785d500161cb422d80bb01de2cfc59785c3271903be04f863f082502ee5ac8b471676170c28240b794022c945908415165902b601080070baa4d84301888b1042280400d8a048033163400c40858d4a297a003c007003f059402a4007800e015400f858f016e075c59b4007820a007c04280550b1e02dc57e8007015902de17e80ba815b49e4597400780aa163c1d88377000e02ec5878b33052e1c7c2e1800b0e5a14ac4628821016e0edc18d9116810b007c02a858f0242099405d8b3a803f0154056810b003e03bc93c808517a903be2ec8145072a01542c7853b09f6205a00fc0ad00aa007c93c8b43010b09f4959401f820a02b4085814505ca015418e8085003e163c0d880ef163105160108001079a2ca2085c055015a163c0d88b6301df17c4959815d09ee15448b685cf06ba03bc2de40ad80aa042c1328001015a051493c8aff06ea0a6c0cf4145815a275c45e87710216099400082ab072234b498040ad80aa042c13280010baa04140a28be524f202b45ec414580aa042c13280010556163c93c8b47063a1d0440b87ff00161cb4923410b8242042c0a289d7118a208402a850302a60afc29d8bb482a70484085814500aa0de4281823b16220a840cf414585ca041402a80850001048602a858f0242051460180bb867602ea0a2c055020a001e1d5866713a6034417e800682432c74085c2e5020a0154042c3ab0cce274c068800782be16c42d4815902a6163c0858085000e064205bc0b7069a30fa077c67f01dd04169c18054816f158c22a40ab89a22d4202ac1050156048408280b700aa2c145058b1707de20743df872901162d4a082c105121a02da082c105028a127c57f4145893e04840828145016e015406f8b110aba365c59780bd07221b341ad41a18e660002082c0550762037c298888b1042051405b810500020dd429d86370609041602a83b101be14c44458821110213c40a285c1016e068429d81051a1e2bf2082c53b00aa0ec406f85d5016e04341aa8357101a343c23981051665068602a83b101be14c44458821028a02dc0108afb021a0e246878b1e828b02dc1d785f300aa2834298887f10be051450281c70286081a0a2c055141a14c44458821028a048639980b7816e01545828b5f141604846438b41071e043440b881f1172438c42d852b0e5a11e40ae8a0b075644d405f84d5077a16642ce855b0a5a070a090c0b716be01545058b0502422d049188478824302dc5ad8b5f00aa282c5828021164e0e3c04f810d166a205c40f833b1172216c295815b0e5a0c545ad861509aa0ca40d08598816f048405b80550356127c2348b468357127c502414593fa0fbc4ff4121816e03a400083750762170402a85d7019a297420340e987160e3c58e40cd942227f41a689fe816f015444f80b7093e037a05bc5c1113e175c02a83ab060e1804445882110fe22e407490b72572056c2d480cd093e2bfc5028b4709aa02dc39682e1167e02e41519180819b015401080cd06ea04844fe8b0b09aa04d6153899c8243008402a80cd0bae1804089c88b1042006a066c0cd15f503a62e0802104b203a41e280f5968e275c59740e9819a14ec5018145167503365008b2d0606104a02ac0cd00aa2c140558703162e343c59a827b0001033624f80551d3a1c0c0008d0f019a2c645838b3704f62d0a066c5c100aa1c0c12782f481770e9c0d5409f93ae0efc29d405580aa027c58b8b5f160a0d34055d23b1681027e02a8021113e274c17e8143164e2d7c59a8b5b05560c7c95840898bae2c645aa8447222a0a1202ad23b0156027c2e085d700aa4ae495e815b017e022405d40558156027c00085c100420fa402a80cd0176156c2b492b7017e03d40748465167d03a61a680e881eb00041fa81128157027c05580f501772d0c58c8b63069a2c1a055c09f0b821574278853110fe220444588b910aa208405d90b705c6056c27286c10b6616a42d886a7095a)) (q (ReplayFast.packedGroup 6 0xdfc0548099020a4c440688261153a246c54940d19556246c54c405f818e017c04c81a701a22a7a0d3c0c70132017c562837d0151017e02f80d18a02034202fc0c70152005404c805f154e0df40a9405f834e031c06a80d10152026410e805f03ba2a441c18aac80bf02a42ed837500be034404c80c7043a29b20d3c11d01a30344063809914dd03460d380c703d203420d3c1cf037504862668f548153031c04c8a6512f202a4063809914c902a60fc87330152031c04c8a6f018e03460a2809914ce29ec0e182a1034d02a606380d50756034406c80a90072144c020812083f3031c04c81bf039e02640638a6f03f20dd41c580990bae051453381c305d106ee063809903f2081c10582010375082e04c88171172133427f8ad8840f02642eb81450c06222c4108a6f040302641f7828c83f3026453441cf8d86031c06a8015013217dc28f813b0e8a3bc42cb823f02ce3ebc4f0856315b5073623d8540838f133455141c3899a29ca0dfc0db00022a020d6c411000d06ae08e8006834707a4003419f870a35a436181a31fda353c37a854522821a1c31c41918aea30341c88c44820f041c0e640c7800e047491d80070d861d142eb80070d860e143bb87130ef616a42d59121047e353c20893511ad207a40828231006e1a1c37a86ed09921b3433c8191018e067c1cc87871182230c3d3885b0bfa156c0b08223169609cc5ad419f968e2d7c5a883e1053640ea063cb11163a031c074871a8323175c9a88b1516b22d4c2338b48831b15741264175802a0ffa0afc5c106d105761d2929c82b32ef438c411f82f6047a0a9c01507ed03ae05880ea82a3095c07c4145824611c201cc1b10071050639e8442827f07745fa413582f6063206dc2bb01b504ce15d837a825f05ec0a8409982f6026200bc47d002d048e0bd813e82430dac36a4113874a0a2a088c39104cd04161c292f2819b114c14140c7962e15a458940bb96b2014c58e40ada7020b9c1fc40a381462cca044c089267e090c35540899fee263c8264007a476001a02bc55d15e10156115887f1102203c3ef824909060802026c0c30039011634881108037021c274801a80330de40ec8018803f17641c7880080330c7c977400780320114003801f0099014e2e182fa809b03742808a0515d60224066401f800e00645758045017e007c59f804d0b861334230862116220e4c93a8b2e809b00645a3800700322bac1cd801f167e170c02280bf099a188200fc019003e022c5a3401f800e00645758045017e32a43ea88c309fe064c588401b8d221654112833b08dd006600c8045003e02fc2ed838d037e429443f881700421a64581801b1649007e003801915de001c0108ae7003e1a6200cc045017e008402680190bb60e340df90a5102e014c4fe8afb06ea0a9c1dd40539242082a00cc08b000e2b8c00c804d808a02b404585db017e0e340df90a5102e064c0d68b0b00462be2022c007008a015402680b9140a2bfc5758b3f01423552026c0c700aa0114029805726c22824230804d13fd014e00389fb00a602ea063c055000e011406380cd940a2bac59f85c30265031e003804500aa031c02b89fd14121a6444588210415031e4fd8af715c6014c1f640558116015205dc02115ce0ef400fc88b1042007a02ac007008a01545028aeb011304cc9c1855280ab001c022805513fa2b8c02bc0c31d550156022801905e6011406685d10d821fec363877506ba0d8438982f68033001c4fd8af709aa0e3c209810d0702207c360885b003201542cc404580ae059402240578112001c02b80bb168e031c5888371167d031e5b58b77018e2e62044c04502ca0222063c1410d3102de0ec8b2c8113001c02b80450bee022404384e90b9e1634005909f03ae35ac30f92170d761ac42fa90eb06c61c440974089818e015c02281d708b6022405b817506fa0eca05bc00700a602da063c0450176261411a86db0b1e4a6c2d885a9094e1a3496386ec8177073c02280570b9e163c005909f0e3e0fac0eb849b242e0d741b088ed09f247ea05bc00700aa02ea02bd38300890156576856303ae2bca029c5c315dd01160298b4100aa15742b48053022600845908aff167a2d0c348808709d235ac0888409081607ac0ec8f55099a2cfc0c98b11116607e40648045165d01560298b4100a6044c2a98105167e02dc02981050226176c2a98601167e21fc45c90a500aa01345a3839b1952489c946864f134e050c02b872d0cd61dc449c8881107e21fc2ed81af08e6133406386cf0246203c5a184f509e615541f187cd092a021c27488f0820b014c08985db0aa6180443f90a503260412089c00715d502de2308b1080a702dc029410b8046077205bc021021602dc57d8b0306ea18cc34c405f863a017a05bc2af016e04d405b81450bb602dc08593510242044c1fa86028243176c1c681bf016e042c9a881130c02180c09082b90d324a8c9bc41219172481a05bc10b00422c9405b8698821700840858afb06ea048440b863a824342940c9912d15f1042e08585c10242205c1f78193162d04868528193225a2c5a085c10b024204d685281448243042c1c685db037e44b409086030972051445c928d0326022c58e41218226042e1c68121214a042a090c81712e5042e896819303b902de1c6888b104225ca029c0ad000e) (ReplayFast.packedGroup 6 0x4442c18116822304443ca808701de22cc0058133042a048c09c81dd171e309c681828e8273021c0888795163a021c08887951616021c088879501de048c19483c1025b205c852826c82471e54005813300024acc1ae8b1d0f2a2c2c98883a0822303bc2c1800b0266044408bcfed0d863efc6a787450e2616ac2d48105046200dc0ea868702c21bb2088c08701de002c09981110ff60d74959811703ba30b4090cb870cb62f02088c087001604cc088811703ba30b45c383711851045e5888aff010e03bc45985830322360c597837904560a540f7831f1a160b3c5a34111810e03bc45981910b06002c09992b306ba360c9888b11256e2bfc59f822b017e175c0888c450da2133416d4111846a06ca084c235024103be0058087095e03ae0058b42810f140404340b7824629da055cac9002e318a043c00b0266021c04a8b28810f002c0998087023a087404a8b43094210ec5798b19160e2cdc14b845c812b04e4148836506ba05041fd92ff0cc9021e005890d1b2e16e48bf872d02862d0c58c8b370536331a02bc5530baa2bac5a08225056100ce2d8803280a304ec53d8b5f021604a413c400b801648ec251800b24764e044bc91f902460144918811d14f62994536892d14d101460059231001648ec4bc91f9232a4e04091852914f629945368a6b14d2299c2428771031e06bc0aa401b83b22b8a005c00b0e4244ec3579351024614a400d8795167e29bc5a08341222e087c16f8b3d07c248b41ed81ce8037002c25286a10e4244ec35793510246015c2ea8b5f14f62d642ae8341222e2d4426b83e11c0617fa005c0ef0f2a015c00d9383024629ec00d909f0d761c7c28f93830b9e03bc02b858f08b6002c2c786a10f2a08542ea8529165a2d645858b3b0b860e241558051099213a45a891fb245a11cc2b1840509de362c81f8d8f03f2475a028c795099a042c0f28f54803703bc3ca8057003604b409d8b2d16be29ec19581290246174420886c116161dd405b80eb07cd006e02b80ef0f2a006a014c5630aba31ea00dc5d5165a2d7c4af85c10aba13c400d84c909d213942ff8b5116b221fc440888508e60f8420290e310be20fc42a883b0926125425f81d1122614e4288850f0882191434a80290cd6025402881170e16000a00dcb5f0aba2cb4087808701d6042c00d80ab1ea9021e5af84f10aba17042ea8b5902222d4434880870b2a04249b392250676437c8ed93468223170426b83e10bfe220442a85110a1e0b047aa91db1f1103be0778111270604d2088c0ef00ae154c08884e9021e04d42e887fb0d820dcc3ba870914de2c845a08235260e041c19682c8826b048c5374111826a1394088413580ae043c08881bb164103be07785cf1f7e163c22d813509d21a4404393670062437c2a4413581de2cf42b18b3d0b1e002c2e78fbf0a5248b42028031046a3fba077c19f08222c84077813504a5067e02b811109d2043c09ac23d1681044619f855300ae175459f8b41168e2cf426b85ff10fe438c42f8134821f07a40cf410989e2157434880870b2a445c9b3876d244a1c24201872d07be0d2c99a410782522d0202bc057020e06dc06a85290a02022c0b2821d0246079c1008173038e088c0a78cf314d632bc0a781af06ea017418e82ab0221041e02b81070a0204740458165043a048c0df85d514d229d40e18a6714ca0e2c2ae82970415041e02b8a6f0116048a065c36119d501ae2788405089e20f499a405783e2140408e808b02ca087402b806b01961574294833d166a2c1421a8b1681970e3406584cd07ea2c9459984351605032e9a885d50bfe21dc43f814f214a44b4587406ba6a201ac041c55d168101ae11d801b098d015e045816526a2087408e850103e217540fe806b0106015c2ff84cd15dd020e445882115c62b945748ae7063a0f02035c08b02ca140429480f10b7202f48da917f00d61aec346872d0d9a02fc0658143020e020c084823f26a20234087423f8ac615745a5410f8baa043a105d17f028646d405f80bd0d9a16e4396823f10e62bf45998b0f045611cc105423f900a201c3d388670a7907f60b2808b023a14a40fe8087021201ac5cd823d8aba006a035c06b0b7107f62638aeb0b7202f48da917f0e5a1b3405f814303f908ee2ea85ff10fe42946578c41040e2fe211acaff03b22c82112c87f214a32bc59741c782a2071c54e82d31549088e2ea8abd04422afa100c1230a5205442fb83d71576080417f42218aba081a0aac31f02a9082e05e91b50d9a0fca103c5c3066108062668123158907f62ea81fd10ca1e9c2f784c5080a316a0fec33f0baa14fc0fe840518b907e611e827e839f13c423985d50ee220344248861026b13c42ae8273080a1e0499a410b816e2c2a068c153021603440e7813500be2b9c596857b0d82427c2e08b26839f017c0688193000106ee12980ee834f0aec208938315fe04ec5a080eb0a9d042e06380d101aa042c55c81538116017a085c05f0326031c068810b037d034606380d500be104402f84e50a52031c2fb86c10ba24e0c054813b0eea1bd42cb82dd23e61d7c79382bd20c502a6360912a80bf017c05480c7013248c48ca80db01a2077455883a91571034602f80c724624654054801501320344553815307522b82068c05f01260c6c872839d06ce031c91880db232a)))) (q (q (q (ReplayFast.packedGroup 6 0x2cf434885950216037c4938b2f072a39ac0508061167a11cc15189e915d60eac89a80bf01fe272c3dd87f9107e0064283849480c301840af4045816604249a8805d011a03bc002801b03d202e45a382a516be2d642eb80a108e6021c34885950216037c4938b3b008a0e2440e89e9139609c457b410b8aba13c40ab8cb5196e3f1a043c5d7073e2d4441f80868213017404680b301de427c22d86a102121e5459f80a1193221143f2836c82132d1c1528b591676170c050849924ee0112077c05d011a02c205bc00502d502ce00d86c113461b1c38980a51596194a046d2310035021e440815e80a3137c046401b80ba006c1028005010e11242ea80b300ba02dc3ca829f1f7e10442df85cf16be12ac02840b7800a021c22485d5003602cc02e8fbf082216fc2e78b471682157459f84db10d5021e02e808703c202da022c31d008902de00d8087162102ae54a87951531021e00d80870f2a2bfc05580870f2a006c059805d14de04bc9c18445168102ae043879500362bfc0438795003602cc0559305167d02ae00d8379010e0e643ca8771016600149c18b4109aa0f1c368855d0156037c15588b3165d021e043805d016e03a60978a7a816f021c059805d003605645a38a7b270603a40398c6d16be207c2e0824a810f017458580b300ba006c0ac82bb06f2021c5ac80a104561ca43dd87df0216091a043c05d00362d1c9c18b5f13461c2405981590576001404380df11662cec0858d00810f175c26a85c100a315742ff888b1042014202ac9a30e261fec1b086c727061b042ed88ff010e4294366887f1ade00dc5af868702be1bac26f8b5080370aec1ea801b2702001405c837f05764c4458a86d304ee398200dc37f00ba4e0409780b30576006c082822906ce0f0c1a18a730dee29ea00dd27906fe0aec988805d270204bc05980050e6e02e400d801514ce29ec5398a7514ee0de414c80a103b21dc42ec84db0aba015200dc005270202e41bf82bb262202cc24f834323f202dc098801b15d20c7c73b40b7a3f20d0c9c080b300ba23fc06087cf016e326c57e829d03de0c7c69240b7835e2d64581809d1665015665384f100aa17fa059c05d016602dc058805d025e001424f89ea81c30cec047876c816f0174058805d016604bc002923b13e227b44fb837113f102ce02e9381016300140a38a1080b71acc059901300b50236348858b07e2107c4e6408791fe03041cb830c81070e4c0a784a910ed01768ca80870e6601740028095023a059404580df0caa2c4450285530bae023404185fe811b22143df8aff0e522cfa043c05d000a0254280811d02ca087404580df26aa195404680871436292452b855d05fd023632a935516ee301c2ae823a810f195406f9355010e08ec1998c9b0559021e9aa8b9b173203ac5b5405d800a017404a811d043a03c435d80b101be1a3405b80bd0d9a16e4396808d010e280a058c7331441017605b8005012a140408e8165043a022c06f85d70c861e7402e8a39142a28d451d84cd05a5017632180e100ba28ac51b8297040e1574516405d8f3a017450e80b081c328645278221149902c61ba831d00ba0ed450f80b1103d02de002809501be022c10e811d0a0202dc2dc80bd0e5a1b3407084d514422c3c043ccc71a42021a070c38b053e1354062808715fa08ac23f8b32810f175418e8087008902de002809501be022c10e8165023a140405b933901c22dd45d98bfd071a0a9425a40e189aa0e24070814f00ba21dc152855d176d038618e8b6716fa01142ae824b103d02de002850101ba025406f808b043a047426a80c5016e0382075c55d0a29038605c80a31c9d02de14f831d00ba011440e87bf02622772058c55d04a902ae062822b053211642cf4087998e205c04381fe81130dd419482a70769021e29787ac80a30dd41948fba808b0dd4902400ba03e405421b8e06800b0014005923b27020052005c045000a002c91d9381025e29da022c08b008a0014479800b016d011691d8005810e0144002879503260114077801504222cb2022c05103d2064c0028795010e03bc0eb80150b06011415d8b5f16b22c2c0858b510d1e0a841f080b0800b01440058005032602ac5a1821116410016028800b032602ac02881e9032603ac0eb8aff0b060aec002404589d21a440ed4005811246dc8f9913703c603840228005167a4b2c1874089967e08d45a0810909d22cf42b483e1011102ae00a80aa81133fa407691dd011102c67eb81eb206d014604381170f2a2c74043800b0266045c3ca8b2d022e0e2c3ca800b026603bc08880150162021c0eb87fb1346480414d8051024629ec0968072822f002c09980ef02220054058811703ba2ed454f81d71346041c09d92011c91045e07781170e960b9400581330222005405887fb1346048c01581390242044407780151346002c09980b12402075c0a0c13b14de08d40838ede82731cd43cb88c91151048e1af874b02da197c03887610601045e588800b02662c840888123010e0644005813301de005405881d70ff6268c1b98709240201443b881171722196c5e54123810e0644005813301de044400a80b10002075c3fd89a302760dcc3849201068a01443b8811715762f2c0838334822f0aac2a98a6f16822bfc08383210ad60652028c34500a10446005813301de) (ReplayFast.packedGroup 6 0x1400f832b0859015e04b813b23f2015a01cc039260d015e0028a6f004b041c778400d802e015c0128375001a0174046854b002e00142588b3a80bb0dd402b80050baa026c1c4860a801b00941ba83b100ae003422480df257a005c0028a111616066457b400d804a015c00b80050baa0174300888b1042025c0068a7a812f0154035402580d64e04012406ba6a2001404c800100d61764300887f117202c44eb80b306ea0e3c4a2801f249e1cb43668097014f07a40038a6c812f0c6c0028099000210b40ae81f3074a001400380cf070a08b41b7910b014e097c04b825a816701ac9a880050bb2180443f88b90162275c00080b324622cba059c005008a001c8fc81348163001404c808d039102ae1bf9215000101ae00280990002068c035409b802e2cea041c3ab023207cc86b80f7063101862bc82c72345017e00080538326017a022c1e90001008e00080050345006e2c583228003000408f80448003008c022801b0002014c0308585000a176440f885b12ba020c58b406180462c42022c04500c202360028007018e1122022c023008a48ec5344045811a008c022408d800a034403080070822014c011812716222c5c361838f000a17dc2ae809b249d014e011805280c329a4011c00500460ff40304065800a0b2a030c065023e019401185d900360004002808d00c2005c097800502f6069a046c0650046006c000800509fe231441085851409021e0318b3c80cb006c4bc8023000a0ff4032808d010e02ac0118017000a13941a6810f14cd02ae03289eb011b008c02a8005018e0bac504406580ca29ba043c00500be27aa032c005018e2812011c087004605ec00d8001057604ec00b806502522d7a043c0230107005c03ad383025d008e00b802300aa29ea032c0051de1015600281ac8047006c000800500be01ac003844900ca147c1ba838b0baa0154002801700be017414f81c100450196032806b802e29ea032c025093e006a02ac0170b862d62012c017168d008e002838b0369006e0118ae5004a001400d938300bd009602a80250046001400d80c701b60e041cc85d915ce2bc4010806515d5018636881bc80ab008c00d8005018e2992012c055004701840128023000a006c02f9383024e0e6c0ee85db162e008408f8b1080c3008c002801b018e29a2012c0530047001401180050036031c06d805f002e29ec5969381168e009419583d1161500861ba80208037006c0308ae480cb047c532406180c2001400d83fd13f5018600d8055802e2bda029c0171639011600293830a3e001c19b401b800a0114003801b2706026405c8e7303be29ca022c51f0035008600285188037001400d805300aa1044010800702763bc402281dd0d262c5a02ac017270210440ac8b1d000a001c02b801725c601541a34057802e17045af4053803600142088021000e18b200dc0050132006c4f5833700a6015c0ba401ba6a2176c0d78005000e11241c286c300c2006c03287710eee1c247db8b15162e157427884810319019600b80050175006e00293510036014c9bc92e280c327fc002802300bb005c5084057800a02640a88053092e4b8a022c00507f900e63848778805335a40104017800a005c0458098802f005c002802902a609aa014c0050355005e00281530a0200140d580168037001400a868b000d005e0028489050d001600b800500ae0194357913b003600a401c80450f2a035439084a506820844350911701be175402e806117ca2fa40ce8bde80bb015c022879500ca1abc02e80d50e420d0488b801b005200e489d8b5904ea0284043404580ca006c014803900ae1abc097913b002e1c8425286a1008a01845e880ab17b22f4c1a085d9222e06745e7404580ca1c8402b86af025e44ec02e8017000a2cfc5a08a6f01420d04108821f222e037c396833f00d62cf201ccfed0d860b3401c402980ae00a403a80828037019489d86af00ba015c014801b000a0004046879517562eb426d8044811b006c00080838052005c575406580ae02da02ec0b100af140400d81dd03e2001400d802900ba015c00b811d02ca022c04a8b69171602345c480eb01bd015e0f88a16805300a426a80b28053019400b800501d244ec06a81cb0e4208441a080df043e445c396801700ae1e5401480831675015e0db805681d3019405bc017003607ec59040b380ca02c600b80b080cb07c403280170036001408e850102ca022c04a81dd09aa037c47f87d30f7e0234336855d18661ca45e2408d8b861704619406583e2176c00b801b000a14040b2808b012a07745218a410442037a00bd21d232a4e04097801b14d60f5400b808d00364e0424f8b8906fe01940ee9195171e4c145b44017811a4e0400d8005002e127c50b408da43a46549c0812f003648ec00b801515722ac455a839b09b6170c93c8ab30aba21dc0a791f91559005e00d800513e6005c520405d80360682022c5c1163a2bdc5ac866d193615742248b0a8037017400d808d008a02dc05580b3025d02ae0f480aa816f011402e80b70f2a02cc07440b7808a023402e80b7025e29ba05bc08d008a08e415d93830d8e07940a04061800a2bfc3ca8162808b0174022801b03d2023457f8795161501160778005003607a405980b9011a017405b810926a201143ca85d9167e2d0423980a100c2)) (q (ReplayFast.packedGroup 6 0x165473c8c8b1d1904a60598329000e027a08ac0d1260a04fa051c0990142028a07dc0fb1691043e087818b030236b2087ce51030a36aa075c0eb1e263c7c2198f1c81f702dc50340eb81d63c8c20d8f1881d7109c07540f1830a10fc0c58ed681d7107478b40cd819a03ac84b841920fd03ae211841d20e90336843906d085e424a05ed091210a10bc83540558266015478a817f1e81015620e842f00aa05fc7a2404ba4fe012a05bc0a10051025e08f810f0536045a030c0eb012e333408440478bd215f4023405f87b20c5a027c04f07ba34d421e405b9e923d1c20c8f4280a709a40a48ba880a30cbc1938c40809f0f740278431083238ca027ce2b084a41a2024c2ef009240fc21f9040809310a4215904a8077158402440258b0e171c90686130b6213840124029807602dc0148d1b15c500ee05b803b0b26299a01dc17b009e0aec05b802915c617b4906803b22c6172c582813b16062c04308812907c20334772404f816e127457d404d8b721cec05e867909c603c2014c0b7093a2bec0148a67003a2bfc1c6926313fa350c8528817011100a60bd802880930cac09485b4805302dc5338029160e15dc582804913fa06dc061857d13fa299c05b861309ce2c0403c856d1bd210347514029809227f400e8aff036e02dc294814b26521f4c3e89163009e1e9c3d28b011616030c1a4856718de00a40984049816e13ac309804900522c1a024d2a7016d00a600e8aff016e052c99487d10f4a161c8b18b0500522c0200ec115036e007491d8a66803b2b8c583814b0bc2012405b8587248a27f445580c3009e1f4c3e88b0b0f7e1e9c3d2804d003a2c0c028916315fa01845804051816e13840248587248a27f419c805100b62c0407d8d38803b02dc00e92e708962c02026cb0715c602dc45587d30f4e014c1a78b01009a2c0a027c0b70bd6463457e8ae3160e178489787d10f4a1f4c3d3814f138a2be4061805f15fe012423b804f0e5a0d245804053a2c602da024c04912f22b8a024cb0524760454583804924622be2024c5e114ce052c05b8049161617ac23b872d00a6364a08ac0b70bd248c4479857d15f22c2c92288a513fa1144581404994ce02dc8b18b01026a2c0c2e49219160e052c0248114826b02dc8b18b010bce171423984cb19b20f4c58392a713f904ce7a4905f02fe3c82077c4211b9e062476640c981de032409f40d79bbe038c7ae816f04063d3c94a8d3f01ae039a098c7811f5d000600092ea80270004009412f80020f9207cc00101f104b60008a8a824f00048c2412380024c0a090c0012515047e00090ce823b0004676411b800216ea08cc00114a1045e0008a3c822300045c0410f80022962086c0011801042e0008c248213000462841078002310a07fc00118b103de0008c6a81eb000460e40f380022bd2077c001171903ae0008c6481d300045e340db800230d206ac0011489034e0008c2a81a3000461e40cf800229e2063c001145d02ee0008be2816f000458440b380022d12058c00116c902ae0008b4e814f00044ac40a380022d5a04fc0011655026e0008b5c81330004507409780023062046c0011635021e0008a6280eb0004610406b800231fa032c0011825018e0008bdc80c31cc41a4405f864a05241c6829f0182082202ec0d30231015e78a80559e42107478d405390d21f5c08a40498fa21e9401440478b961832022c32f064e2922021c0e3014500e60008b3880531774278855f12fd00260008008802347c420791ad00220692012c71f23f6427a011c6c113461a9c0218d388043383481480f31cfd007e0008bd703b230aa006c00d00022eea00dc0010091005e000930c802b00045eb82a314b100360008a59145e0a5c51e4007800208da002c22b0d050006000800500510006002805f0156001c2ec800116420e3c00b8001004629ac0978a01000a011457d810d103e216c4ae817c800f000400b8b2c800302ac000800500a600540038023000a00e41a28f84800f005400d800d140a001c53785650041001e00b8005000e02342ae80f51682230c976885b03522cfa00ac01f002900860128b42802b00041d2801b001a156c010808d0892037c00a92bd0ba21d2c012805509ee1e4c38f91a32716147402388ad026e1f3408d405580aa15ac5058b0502d22bc202ac00513d629944df8a74804b0054537856b0ade021c5a04021801a15942ae8563004629d41378a708037003400d8017000a2cec5a382ab06ea14ec18e88190fea008c6368a7b025e15942b78b6300c22d4200dc00d002e006c6368a7b025e15942b7802116c5006e00b8005000e02341c2855d0ac62d7c5a8833b0e3e448436486b9011e312400d402180c62d42006c00d003f00040028052801b003493c8023003e00349c180050132051402e8a6e803f003400b801f00ea29ea00fc01714220014046806510fe222c22d88b910422cec29d927901e900360358005001a015c010808d004a0dd401c8289003e207c16a936080730cac20b402580d6003402b8021011a04ec01c9381000a009201cc001246229ba010c039000a027c1c785d900022cd42e08021014d00e62e88017000a025c43f88811172015442a80f513ae29b41bf8b350b8200e204bc0050a624e045a04057801a01ac02b8411000a001c02e85c126c20b5c53a405d86ea) (ReplayFast.packedGroup 6 0x3d247a0841d1e89005e2178f12801b0014389871d0ec2495424e802d113200d2002c6e50dce427c01c871d000a001c27084eb24aa139c30e83f901f600342be8593234e0244311400d8dca001400384e109d64954273861d01f6172c84f80390e3a0fe4644803b0dce005c015400580721c4c38e803b0dca427c37391f9000a172c27084eb24aa139c3bd861d07f20d7c1ae836301f6005c006802b9442004a006c57d0019005e90c91a68027005c747820c801f0244018400d8c121d4c3b083110626226434d86fe800b08748fc80390e261c7401d86e5213e129437386cd0012003c20880a90ff61744006835f06ba0d8c01580050ea60c441898899228e1a6c2de85430bea056c2cb4005801a02643b6872d0e9648b406f80050092004c062840501ea157c81f40138132037c006840518de35846ae903f1d7a212442880130abe037401f87f101ea0a0407b400580ca018c002806a80570cec3b0813b01223dbc7708f711bbe10fc0b3400f80121b9404c91f900721c4c38e803b213e129437384ed001e04ec0008fbf0b5201043aa8761023e041401583670d3a08bc36e889919a2115c06b40418dca129484f91f9001e00240008385027603e404c846b00721c4c38e86e700821d4c082869d0c9901063b68187011e0c241858d36801f002401c871d09da1b9404c91f900761294373833b124e1654070869d020a02e4020815b182a003a020c0df0132003403780b91d0e39fc72f8e85041e14bc73e86151d0500e6372909f094a466c7f689a3104e002400380010676445c01c40018172026403780f90276394c0398001010d00f604c80151cc900ee38e82508073268c4138029801213b200ec5870975006e05585cb093a2c8c0128029140e006c57685ed12f2065c3078b3d14e204ec19581790ec2209c92e927f012201dc6f6401b8052281c05585cb24322d340128b4b09e206bc2f0801d079e164c5a886130ee24ab43eb851b003500a6055802500522bb4931801d94e202ac2e59219169a12745918b4b003a00ec59e402980fe02aa00ec0ab093a04ec53885cb243247e44bc8058803713845a440178806083420d84272071003e03a806f1c9d001e00e80cf247600f407180170036001c0f48096800f00f400b8007024e038c00d86c3001e09742898029236e478c01c902f204e124403040398d860e1412f823104ba46dc28980e31a9e3fb499386b707921d7c389876101ca1bb401b84ed0cf611b2007c1270d860e14007803901b2096c0fa822f25ba21747f6875f129900e61c28041264d00a6361825d1cfe46dc7408d4f1fda0b443af87550ec2395c7438e8904c63a1200dc02901c60a8c039400381b6000c07440178116104401e93810136001c00b80e3002a049c36087fb0d8e268c04a835d06c20794389811d076a205c40e90a50f7e1f74058808d014a2b2c01b86870dd6132426f8039015601ec08080bf052607b486f8681044e00ac00d8731244e037c0a18ffc81371b049c080e30d5e049c04a84110ff61b1c04589a3002a0d741b081e502421c4c058808d014a2b2c01b86870dd6132426f80e3002e0ed440e87dd0f7e205c3ff8039015601ec0808103017e44d414980df03da1a0439882271f6a0bc412282ab01d10236093808d007207bc0fb913f0ebe400204ad3810165005e00b80b280eb030c062811080df038c037401d8012026404a801d000e01d404f80390166002404d8001270601ca04dc2ab0712001c00b800904321c244d1807280eb001c04f800702f6147c09d8074812b007404a80b3053e07a4046409581660a94014408781a60a94074407580023b8200ac2a7002901ce05c8e6500df02dc05180ba803b00744bc80f2807b002404c401d807a002403785e7035e48c490e8039225e1f3c1ea801d018e045c04e80d4803b0f543bf9381003a036c08a80e8803b0f5404685e7225e1f3c0d7809d003901be91881b702f601bc0a4812d012a03fa037c1b702f601bc08c8087022e0e8c14881ef1b3605cc794406fa702001c03780c300e6042408684cf0bca0f4a039c393000e06e43e987d10fda200c039813f053a0be2039c3a312ce1cb44d9878f0dae16a4948864b0e26019a037c12301fe01d4068812f03720aac19091e0807b0024039803d000e026201ec09b00de075c04f817b02760c84000803c80df0e4c06f86750fa2200c04f806f016101d604380c100e9026e0a4817b036e05940f88501012a037409d81731d263b3400080c880e7041c0db8119000e042c195811d058a01cc443829f005207a408640898eba1baa018c03101f1015602a896e80a7016c265805280b7016c21784231e7d014e0298269189d01660b9816717263b32018c13b02ed006627e82b702e1000e04f8019011204a405981d9054a0de43f087e30fbe00c43ed87f7107220543d488190136000c1618351110d000e385870d0b8a0764053847d0472038c05c80a102560494286850b026202ac03d84d91a921104113849501fa1a8c337805908ea000a00cc0e3025202cc23e82390172028404482a50fc21fdc00c8039067639fa018c0e301660764152847d047202e4050858f006239d2044c0e3025202cc0ec82a506f211f411c80b9014202bc12386a106a60d640448819103a1fd43df82c3109e32840558131213e026a098c50d0a16))) (q (q (ReplayFast.packedGroup 5 0x184c000800709d6172c00180050ef21d7437940058002001c27580030de60004003835f0d0e1d743ab882700ce1c1c2d880688003000435d86b1011e00242e5801b000a498c00b801d0d0e1d743b180670ef20ad41ae8311062601b400c401d800a002427580030de5005e00292450011001600086bb0d62002400f802d0d821b0c05c801b003a023c0e5821d0006001400b83390056458c06e809101cd005e3b685910afa47e400b400580021aec3588009003e0014016c59301c1001600086c1003e1b0c004801d0b96072c00186f322c648640e980910482001200fc0090b960004374868700ce084c2d886108037002400e85cb00021aec358808f0d861b040e580030bda0f2c03f83a7027602e400d86910dd21a1c888860d00ce012c3ae8763056e4bc46b387791a260d8405a401b80021b0400483cb0396007409d807f12f21b0c001927f00362884379813d03a6024400f81671b4620c442e401f81723c0c72b8eff003e36fa015c13b004e00aa00dc01b001201fc00086c10d8602e40e5801d079604ec1d385ed0b961aec358808f00061bcc09e81d3009600c43bc91fd005900c60d880010d761ac404780030e261dcc03381130466020a016c361074e01c402e8292805702e45108f0b1e0e3c2472b87810109006e004807f00021b0436183cb039600744bc86bb0d62023c3b685910afa005e07687670eda03e409d927f0122005c0138029005601f400d402b9b7a086c6e54029817239646e08f111e1a007e21b80fa802f024407c800d017203e403b844d1d6636c44478e1d01f50036197832d1641002600480170001001609d80b90c46059c07d8e528003427c0e5800323f21bc43768691000a003400a800900010056343868d0006268c3fd871306c2117a006c0030dda1a1c34685cb104e1dec389875d06c200dc34f85b30c1d000605c8099002a01bc000833b025239fa002d255082200a2001c00d0012001c10e81cb000a1a1c371909f23f2007c00181e9020a1a74370401f800a003400389a30ff61d7c01d875d0ea20d7c1ae82a88007026400a91f3017201bc00080031cea0cec00f83291cfd001601580050de900ae00680070012005e36086c323f2026405c806f007900360028613001a1b8c3ae8826801b16440028047234e006c2c38591001a268c41380ed0b260014023804f012201fc02f85930b22161c00689a3104e03b4002804f012201fc24e925524fe10e435886bb027603e4023802d002e1564015814b00a6023c0668537017a0b042658b88805b00ac4b580550eb6033402b8559042e14dc8414017802e3c7c20c8f18802f108c00b402b80b6) (ReplayFast.packedGroup 4 0x1ac400e8091003100760b98ccb0756073200dc009002a024c006801b00061bb200dc001000e172c00186e90d0e1dec1ae80ca801f002400a8001000e127400284e109ce003a00ac001000e1c7c2c3909f0dd21dba006c00d0002001c24e813b0002001c2f681b10012138407c84e7000a172c90c860f002a00646658cd106ba1dec3bc86b108010066210818301dd0056017803f0389003600080070012138407c84e7000a12742e59219004a037c0b9813b0122108407783b9029a052c1958b848013005407c80050002001c92a849d001216442c38091003225e400d801d001a04ec07c8029004e059c03c8080803b001400080070032495400a80b90012006c2c8849d0b0e04ec00e804b0b9601344bc809101f2000c343875d0eae019c3bc82b706c202d4510802b001a008200ec001000e000c0448826802b000c36080150dd5006e00080070b0e1644001801a8033000400380090b0e16442e5800300321844011801b87f203b43288826803300640008007008e05cc00280090b2202442c39255093a172c308813b004603e400b8ce90842014426c80448033000400380090b0e1644023800524aa12746448c8d270249fc3ae8091002e013c447844c802f04ec05c80f902e62e4c0b380fb1ca100260008613000d0016000800709d6)) (q (ReplayFast.packedGroup 3 0x172c005400f801a000400380050b264e0c27080231149002e413877b0e260d842c440098abe00240a78b34801300247a1841b1e8d002608d84271e7d0016000800722c6000400385cb0012003c6468761000a49549c087550ebe49e44bc849d015a48640488173002e002c86f830e801f00240008007093a0d12006c00122c6001a005c0f902760034005800f01e2372c2198dc2801f3c8c6e484371e2d002e05c80f9004e01e4007800b1c8636cc6ea82ed0085003e0c08dd71ba2098c6ec400d817203e409d816701f6043c72d400980120054000800709c203e42738005093a172c09d8093001a003c2be86090036) (q (ReplayFast.packedGroup 2 0x3400080070b96164c93183cb093a000c012921901be0044376800724aa02e430981d324fe002407d8e6d1cc2085c732400982f60c3c00992930336284c07580090cf9002e00080070b9600142c99255093a0f3c90c800b228a1db423180348017000400380050b26172c30785b30c26000c34686870dd2) (ReplayFast.packedGroup 1 0x2001c2e580050b26002c00186870eb21d7c41387790dd2019c019860c800700140058343001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29093 : (runProg 6 (evenMask 217) (s29093,get4 s29093 0) p29093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h62 h78 h80 h88 h103 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have good : Claims4 f s29093 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R Z7567 u88 88),(R u1 Z15 1)⟩,⟨(R u20 Z991 20),(R (R Z4755 u14 14) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1763,Z5527,Z1763,Z1763⟩,⟨(R Z2458 u16 16),Z6807,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z174,Z3759,Z7769,Z174⟩,⟨Z1190,Z4924,Z1190,Z1190⟩,⟨Z1930,Z5801,Z1930,Z1930⟩,⟨(R u113 Z2616 113),(R Z6972 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4051 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1394,(R (R Z5092 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2133,Z6262,Z2133,Z2133⟩,⟨(R u113 Z2928 113),(R Z7231 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z569,Z4252,Z569,Z569⟩,⟨(R u93 Z1531 93),Z5230,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2277,Z6538,Z2277,Z2277⟩,⟨Z3216,(R (R Z7438 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z7617 u128 128),(R u65 Z34 65)⟩,⟨(R u20 Z1007 20),Z4799,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1823,Z5580,Z1823,Z1823⟩,⟨(R u49 Z2500 49),Z6832,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z263,Z3843,Z263,Z263⟩,⟨(R u20 Z1212 20),Z4969,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1962,(R Z6026 u128 128),Z1962,Z1962⟩,⟨Z2734,(R (R Z7074 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z455,(R (R Z4130 u14 14) u78 78),Z455,Z455⟩,⟨Z1416,(R (R Z5116 u14 14) u78 78),Z1416,Z1416⟩,⟨Z2185,(R (R Z6322 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7266,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z606,Z4430,Z606,Z606⟩,⟨(R u93 Z1582 93),Z5268,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2306 45),(R Z6626 u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R (R Z7462 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R Z7654 u88 88),(R u65 Z67 65)⟩,⟨Z1108,Z4829,Z1108,Z1108⟩,⟨Z1840,Z5654,Z1840,Z1840⟩,⟨(R u49 Z2524 49),Z6865,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z308,Z3884,Z308,Z308⟩,⟨Z1327,Z4997,Z1327,Z1327⟩,⟨(R u39 Z1999 39),Z6114,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z7112 u88 88),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4150 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u124 Z1455 124),(R (R Z5141 u14 14) u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2215,Z6394,Z2215,Z2215⟩,⟨(R u124 Z3030 124),Z7354,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z750,Z4534,Z750,Z750⟩,⟨(R (R Z1653 u80 80) u88 88),Z5432,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2330 45),Z6753,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3397,(R (R (R Z7488 u16 16) u80 80) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,Z7712,(R u65 Z116 65)⟩,⟨Z1146,Z4888,Z1146,Z1146⟩,⟨Z1862,Z5718,Z1862,Z1862⟩,⟨(R u113 Z2558 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3998,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1358,Z5046,Z1358,Z1358⟩,⟨(R u120 Z2070 120),(R Z6186 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2839 u103 103),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z547,(R (R Z4186 u14 14) u78 78),Z547,Z547⟩,⟨(R u93 Z1486 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2246,(R Z6459 u88 88),Z2246,Z2246⟩,⟨(R u124 Z3094 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z929,Z4656,Z929,Z929⟩,⟨Z1723,Z5474,Z1723,Z1723⟩,⟨(R u45 Z2395 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3530,Z7515,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R Z7572 u88 88),(R u65 Z21 65)⟩,⟨(R u20 Z995 20),(R (R Z4759 u14 14) u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1799,Z5536,Z1799,Z1799⟩,⟨Z2466,Z6812,Z2466,Z2466⟩⟩,⟨⟨(R Z188 u84 84),Z3763,(R Z7775 u128 128),(R Z188 u84 84)⟩,⟨(R Z1195 u88 88),Z4930,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1938,Z5966,Z1938,Z1938⟩,⟨(R u120 Z2660 120),(R Z6980 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z392,Z4070,Z392,Z392⟩,⟨Z1402,(R (R Z5097 u14 14) u78 78),Z1402,Z1402⟩,⟨Z2151,(R (R Z6294 u16 16) u80 80),Z2151,Z2151⟩,⟨Z2946,(R Z7236 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z579,Z4326,Z579,Z579⟩,⟨(R u29 Z1554 29),Z5238,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2281,Z6570,Z2281,Z2281⟩,⟨Z3237,(R (R Z7445 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R Z7635 u88 88),(R u1 Z40 1)⟩,⟨Z1042,Z4803,Z1042,Z1042⟩,⟨Z1827,Z5599,Z1827,Z1827⟩,⟨(R u113 Z2508 113),Z6841,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z276,Z3853,Z276,Z276⟩,⟨Z1254,Z4974,Z1254,Z1254⟩,⟨Z1972,Z6046,Z1972,Z1972⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7080 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z475,(R (R Z4135 u14 14) u78 78),Z475,Z475⟩,⟨(R u20 Z1424 20),(R (R Z5121 u14 14) u78 78),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2189,(R (R Z6334 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u126 Z2990 126),(R (R Z7294 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z615,Z4466,Z615,Z615⟩,⟨(R u93 Z1592 93),Z5279,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2313 109),Z6690,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,(R (R Z7468 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R (R Z7666 u88 88) u128 128),(R u65 Z71 65)⟩,⟨Z1117,Z4838,Z1117,Z1117⟩,⟨Z1850,Z5666,Z1850,Z1850⟩,⟨(R u49 Z2530 49),(R Z6877 u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3889,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1333,Z5006,Z1333,Z1333⟩,⟨Z2030,Z6130,Z2030,Z2030⟩,⟨(R u126 Z2778 126),(R Z7151 u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z518,(R (R Z4155 u14 14) u78 78),Z518,Z518⟩,⟨(R u29 Z1469 29),(R (R Z5148 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2229,Z6410,Z2229,Z2229⟩,⟨(R u124 Z3034 124),Z7371,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4555,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5442,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2357 109),Z6757,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3432,Z7494,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,Z7735,(R u65 Z126 65)⟩,⟨Z1151,(R (R Z4907 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1866,Z5732,Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z357,Z4010,Z357,Z357⟩,⟨Z1368,(R (R Z5061 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u120 Z2075 120),Z6202,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2878 120),(R (R Z7194 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z555,Z4199,Z555,Z555⟩,⟨(R u93 Z1491 93),Z5209,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2253,(R Z6478 u88 88),Z2253,Z2253⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4692,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1734,Z5493,Z1734,Z1734⟩,⟨(R u109 Z2409 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3538,Z7524,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,Z7582,(R u65 Z25 65)⟩,⟨(R u20 Z999 20),(R (R Z4767 u14 14) u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1814 u103 103),Z5544,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6820 u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z192 u84 84),Z3794,Z7784,(R Z192 u84 84)⟩,⟨(R Z1199 u88 88),Z4953,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,(R Z5982 u88 88),Z1943,Z1943⟩,⟨(R u124 (R u120 Z2671 120) 124),Z7017,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4087,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1408,(R (R Z5104 u14 14) u78 78),Z1408,Z1408⟩,⟨Z2158,(R (R (R Z6303 u16 16) u80 80) u88 88),Z2158,Z2158⟩,⟨(R Z2970 u60 60),Z7242,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4344,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1564 29),Z5247,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2285 124),Z6578,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7451 u16 16) u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z7640 u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z4812,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5616,Z1831,Z1831⟩,⟨(R u113 Z2513 113),Z6849,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,⟨(R u93 Z1287 93),Z4982,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z6066,Z1976,Z1976⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7084,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z499,(R (R Z4140 u14 14) u78 78),Z499,Z499⟩,⟨Z1440,(R (R Z5128 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2199,Z6350,Z2199,Z2199⟩,⟨Z3018,(R (R Z7300 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4514,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z5302,Z1606,Z1606⟩,⟨(R u109 Z2318 109),Z6720,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,(R (R Z7477 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,(R (R Z7677 u88 88) u128 128),(R u1 Z90 1)⟩,⟨Z1128,Z4844,Z1128,Z1128⟩,⟨Z1854,Z5675,Z1854,Z1854⟩,⟨(R u113 Z2550 113),Z6901,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z334,(R (R Z3979 u14 14) u78 78),Z334,Z334⟩,⟨Z1347,Z5014,Z1347,Z1347⟩,⟨(R u39 Z2035 39),Z6146,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2807 39),(R Z7176 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z536,(R (R Z4164 u14 14) u78 78),Z536,Z536⟩,⟨(R u29 Z1473 29),(R (R Z5156 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,Z6426,Z2237,Z2237⟩,⟨(R u124 Z3080 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4570,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6769,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3463,(R Z7501 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,Z7741,(R u65 Z130 65)⟩,⟨Z1167,(R (R Z4911 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1870,Z5742,Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z365,Z4016,Z365,Z365⟩,⟨Z1382,(R (R Z5066 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u45 Z2084 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R (R Z7201 u16 16) u80 80) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z560,Z4208,Z560,Z560⟩,⟨(R (R u93 Z1499 93) u125 125),Z5217,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2266 u60 60),Z6494,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z979,Z4737,Z979,Z979⟩,⟨Z1749,Z5511,Z1749,Z1749⟩,⟨(R u109 Z2421 109),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3543,Z7533,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7604 u128 128),(R u65 Z29 65)⟩,⟨(R u20 Z1003 20),Z4772,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1819,Z5554,Z1819,Z1819⟩,⟨(R u49 Z2491 49),(R (R Z6828 u88 88) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3814,Z7818,(R u65 Z232 65)⟩,⟨Z1204,Z4965,Z1204,Z1204⟩,⟨Z1948,Z6002,Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4102,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R (R Z5109 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2176,(R (R Z6313 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u126 Z2978 126),Z7251,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z595,Z4378,Z595,Z595⟩,⟨(R u29 Z1568 29),Z5259,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2297 45),Z6606,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R Z7455 u16 16) u80 80),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R Z7646 u88 88),(R u65 Z63 65)⟩,⟨Z1095,Z4817,Z1095,Z1095⟩,⟨Z1835,Z5638,Z1835,Z1835⟩,⟨(R u113 Z2517 113),Z6857,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3880,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1304,Z4990,Z1304,Z1304⟩,⟨(R u39 Z1987 39),Z6078,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u126 Z2769 126),(R Z7107 u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4145 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u124 Z1446 124),(R (R Z5133 u14 14) u78 78),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2210,Z6366,Z2210,Z2210⟩,⟨(R Z3024 u60 60),(R Z7336 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4526,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1629 u16 16),Z5425,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2324 109),(R Z6736 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3378,(R (R Z7484 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,Z7690,(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),Z4854,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1858,Z5701,Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6906,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3990,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1354,Z5028,Z1354,Z1354⟩,⟨Z2043,(R (R Z6174 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u120 Z2820 120),Z7183,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z543,(R (R Z4169 u14 14) u78 78),Z543,Z543⟩,⟨(R u29 Z1477 29),(R (R Z5164 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,(R Z6450 u88 88),Z2241,Z2241⟩,⟨(R u124 Z3087 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4599,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5463,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2385 45),Z6777,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3495,(R Z7506 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z159,Z3739,Z7748,Z159⟩,⟨Z1172,(R (R Z4916 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z5768,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6952,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4030,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1386,(R (R Z5088 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u109 Z2115 109),(R Z6246 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),Z7208,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z564,Z4220,Z564,Z564⟩,⟨(R u29 Z1505 29),Z5225,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2270,Z6526,Z2270,Z2270⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z985 u84 84),Z4750,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1759,Z5521,Z1759,Z1759⟩,⟨Z2443,Z6799,Z2443,Z2443⟩,⟨Z3568,Z7548,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z7568 u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z992 20),(R (R Z4756 u14 14) u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1765,Z5531,Z1765,Z1765⟩,⟨(R Z2459 u16 16),Z6808,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z178,Z3760,Z7770,Z178⟩,⟨Z1191,Z4926,Z1191,Z1191⟩,⟨Z1934,Z5806,Z1934,Z1934⟩,⟨(R u113 Z2617 113),(R Z6973 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4052 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1395,(R (R Z5093 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2136,Z6270,Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R Z7232 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z573,Z4314,Z573,Z573⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5234,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u124 Z2278 124),Z6542,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3232,(R (R Z7442 u16 16) u80 80),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R Z7622 u128 128),(R u1 Z36 1)⟩,⟨(R u20 Z1008 20),Z4800,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1824,Z5592,Z1824,Z1824⟩,⟨(R u49 Z2502 49),Z6833,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z266,Z3845,Z266,Z266⟩,⟨(R u20 Z1213 20),Z4970,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨Z2744,(R (R Z7075 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z459,(R (R Z4131 u14 14) u78 78),Z459,Z459⟩,⟨(R u20 Z1418 20),(R (R Z5117 u14 14) u78 78),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2186,(R (R Z6323 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u124 Z2987 124),Z7272,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z611,Z4434,Z611,Z611⟩,⟨(R u93 Z1583 93),Z5270,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2308 45),Z6630,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3330,(R (R Z7464 u16 16) u80 80),Z3330,Z3330⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R (R Z7659 u88 88) u128 128),(R u65 Z68 65)⟩,⟨Z1111,Z4831,Z1111,Z1111⟩,⟨Z1846,Z5658,Z1846,Z1846⟩,⟨(R u49 Z2525 49),Z6867,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3885,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1328,Z5001,Z1328,Z1328⟩,⟨(R u39 Z2001 39),Z6118,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z7113 u88 88),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z512,(R (R Z4151 u14 14) u78 78),Z512,Z512⟩,⟨(R u124 Z1458 124),(R (R Z5142 u14 14) u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2219,(R Z6398 u128 128),Z2219,Z2219⟩,⟨(R u124 Z3031 124),Z7356,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4536,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5434,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2331 45),Z6754,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3399,(R Z7489 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R Z7717 u128 128),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),Z4897,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1863,Z5719,Z1863,Z1863⟩,⟨Z2574,(R (R Z6933 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,⟨Z1359,(R (R Z5058 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2071,Z6189,Z2071,Z2071⟩,⟨(R u120 Z2867 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z548,(R (R Z4187 u14 14) u78 78),Z548,Z548⟩,⟨(R u93 Z1487 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,(R Z6462 u88 88),Z2247,Z2247⟩,⟨(R u124 Z3098 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4671,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1729,Z5476,Z1729,Z1729⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6783 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3533,Z7516,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R (R Z7577 u88 88) u128 128),(R u65 Z22 65)⟩,⟨(R u20 Z996 20),(R (R Z4761 u14 14) u78 78),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1800,Z5537,Z1800,Z1800⟩,⟨Z2472,(R Z6817 u128 128),Z2472,Z2472⟩⟩,⟨⟨Z189,Z3764,Z7776,Z189⟩,⟨(R Z1196 u88 88),Z4932,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1939,(R (R Z5970 u16 16) u80 80),Z1939,Z1939⟩,⟨(R u124 Z2662 124),Z6986,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4076,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1405,(R (R Z5101 u14 14) u78 78),Z1405,Z1405⟩,⟨Z2152,(R (R Z6297 u16 16) u80 80),Z2152,Z2152⟩,⟨Z2956,(R (R Z7237 u88 88) u128 128),Z2956,Z2956⟩⟩,⟨⟨Z580,Z4330,Z580,Z580⟩,⟨(R u29 Z1555 29),Z5240,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2282 124),Z6573,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7446 u16 16) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R Z7636 u88 88),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4804,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨(R u113 Z2509 113),Z6842,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z277,Z3854,Z277,Z277⟩,⟨(R u29 Z1255 29),Z4978,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z6050,Z1973,Z1973⟩,⟨(R Z2757 u56 56),(R (R (R Z7081 u16 16) u80 80) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z479,(R (R Z4136 u14 14) u78 78),Z479,Z479⟩,⟨Z1425,(R (R Z5122 u14 14) u78 78),Z1425,Z1425⟩,⟨Z2191,(R (R Z6342 u16 16) u80 80),Z2191,Z2191⟩,⟨(R u126 Z2991 126),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z616 u80 80),Z4470,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1593 93),Z5284,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2314 109),Z6714,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,(R (R Z7470 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z87,Z3683,(R Z7667 u88 88),Z87⟩,⟨Z1118,Z4839,Z1118,Z1118⟩,⟨Z1851,Z5671,Z1851,Z1851⟩,⟨(R u49 Z2531 49),(R Z6880 u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z328,Z3974,Z328,Z328⟩,⟨Z1335,Z5007,Z1335,Z1335⟩,⟨(R u39 Z2031 39),Z6134,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u126 Z2780 126),(R Z7157 u128 128),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z519,(R (R Z4156 u14 14) u78 78),Z519,Z519⟩,⟨(R u29 Z1470 29),(R (R Z5150 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2232,Z6414,Z2232,Z2232⟩,⟨(R u124 Z3035 124),(R Z7382 u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z776,Z4556,Z776,Z776⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5443,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6758,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3434,Z7495,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,Z7738,(R u65 Z127 65)⟩,⟨Z1154,(R (R Z4908 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1867,Z5733,Z1867,Z1867⟩,⟨(R u49 Z2586 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z359,Z4011,Z359,Z359⟩,⟨Z1370,(R (R Z5062 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u120 Z2076 120),Z6210,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7195 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z556,Z4200,Z556,Z556⟩,⟨(R u93 Z1493 93),Z5211,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2255,(R Z6482 u88 88),Z2255,Z2255⟩,⟨(R u124 Z3102 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z934,(R (R Z4733 u14 14) u78 78),Z934,Z934⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨(R u109 Z2411 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3539,Z7525,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7587 u128 128),(R u65 Z26 65)⟩,⟨(R u20 Z1000 20),Z4769,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1815,Z5546,Z1815,Z1815⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6821 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z193 u84 84),Z3799,Z7785,(R Z193 u84 84)⟩,⟨Z1200,Z4954,Z1200,Z1200⟩,⟨Z1945,Z5986,Z1945,Z1945⟩,⟨Z2681,(R (R Z7053 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4094,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1409,(R (R Z5105 u14 14) u78 78),Z1409,Z1409⟩,⟨Z2159,(R (R Z6306 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7248,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4348,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1565 29),Z5248,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u124 Z2287 124),Z6586,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3263 u125 125),(R (R (R Z7452 u16 16) u80 80) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R Z7643 u88 88),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),Z4813,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z5618,Z1832,Z1832⟩,⟨(R u113 Z2514 113),Z6850,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3866,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1292 93),Z4984,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1978 39),Z6070,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2763 120),Z7088,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z500,(R (R Z4142 u14 14) u78 78),Z500,Z500⟩,⟨Z1442,(R (R Z5129 u14 14) u78 78),Z1442,Z1442⟩,⟨Z2203,(R Z6354 u88 88),Z2203,Z2203⟩,⟨(R Z3020 u60 60),(R (R Z7303 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4516,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1624,Z5419,Z1624,Z1624⟩,⟨(R u109 Z2319 109),Z6724,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R (R (R Z7478 u16 16) u80 80) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R (R Z7684 u88 88) u128 128),(R u1 Z91 1)⟩,⟨Z1138,Z4849,Z1138,Z1138⟩,⟨Z1855,Z5687,Z1855,Z1855⟩,⟨(R u113 Z2551 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,(R (R Z3980 u14 14) u78 78),Z340,Z340⟩,⟨Z1348,Z5020,Z1348,Z1348⟩,⟨(R u39 Z2037 39),Z6154,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2815 120),Z7178,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z539,(R (R Z4166 u14 14) u78 78),Z539,Z539⟩,⟨(R u29 Z1474 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,Z6434,Z2238,Z2238⟩,⟨(R u124 Z3081 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4588,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2382,Z6771,Z2382,Z2382⟩,⟨Z3464,(R Z7502 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z7742,Z141⟩,⟨Z1169,(R (R Z4912 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5754,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2603 113),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z366,Z4024,Z366,Z366⟩,⟨Z1383,(R (R Z5067 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u45 Z2089 45),(R (R Z6235 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7202,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z561,Z4212,Z561,Z561⟩,⟨Z1500,Z5221,Z1500,Z1500⟩,⟨(R Z2267 u60 60),Z6498,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u126 Z3202 126),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z980,Z4738,Z980,Z980⟩,⟨Z1750,Z5512,Z1750,Z1750⟩,⟨(R u109 Z2424 109),Z6793,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3563,(R Z7538 u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,Z7605,(R u65 Z30 65)⟩,⟨(R u20 Z1004 20),Z4773,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1820,Z5558,Z1820,Z1820⟩,⟨(R u49 Z2493 49),Z6829,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3816,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1206 20),Z4966,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1950,Z6006,Z1950,Z1950⟩,⟨(R u113 Z2719 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4122 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R (R Z5110 u14 14) u78 78),Z1413,Z1413⟩,⟨Z2182,(R (R Z6314 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u126 Z2979 126),Z7257,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z599,Z4380,Z599,Z599⟩,⟨(R u29 Z1569 29),Z5261,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2298 45),Z6614,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,(R (R Z7457 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R (R Z7651 u88 88) u128 128),(R u65 Z64 65)⟩,⟨Z1096,Z4819,Z1096,Z1096⟩,⟨Z1836,Z5642,Z1836,Z1836⟩,⟨(R u113 Z2519 113),(R Z6862 u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3881,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1307,Z4991,Z1307,Z1307⟩,⟨(R u39 Z1989 39),Z6086,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z7108 u88 88),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4146 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u124 Z1449 124),(R (R Z5137 u14 14) u78 78),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2211,Z6374,Z2211,Z2211⟩,⟨(R u124 Z3026 124),Z7344,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4527,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1630 u16 16),Z5426,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u109 Z2326 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3393,(R (R (R Z7485 u16 16) u80 80) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3713,Z7697,(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),Z4858,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1859,Z5708,Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6910,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3994,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1355,Z5036,Z1355,Z1355⟩,⟨Z2045,(R (R Z6175 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u120 Z2822 120),Z7184,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z544,(R (R Z4171 u14 14) u78 78),Z544,Z544⟩,⟨(R u29 Z1483 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2242,(R Z6454 u88 88),Z2242,Z2242⟩,⟨(R u124 Z3088 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z900,Z4619,Z900,Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5464,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2386 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3510,(R Z7508 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3741,Z7750,(R u20 Z160 20)⟩,⟨Z1173,(R (R Z4920 u14 14) u78 78),Z1173,Z1173⟩,⟨(R Z1920 u103 103),Z5773,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z6953,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4046,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1388,(R (R Z5089 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u109 Z2121 109),Z6250,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2907 49),(R Z7214 u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z565,Z4228,Z565,Z565⟩,⟨(R u93 Z1527 93),Z5226,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u124 Z2271 124),Z6533,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7434 u16 16) u80 80),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4751 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1760,Z5522,Z1760,Z1760⟩,⟨Z2452,Z6800,Z2452,Z2452⟩,⟨Z3569,(R Z7551 u128 128),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R Z7570 u88 88),(R u65 Z19 65)⟩,⟨(R u20 Z993 20),(R (R Z4757 u14 14) u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u39 Z1770 39),Z5533,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2460 u16 16),Z6810,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z182,Z3761,Z7773,Z182⟩,⟨Z1192,Z4927,Z1192,Z1192⟩,⟨Z1936,Z5842,Z1936,Z1936⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6975 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z380,Z4056,Z380,Z380⟩,⟨Z1396,(R (R Z5095 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2146,Z6278,Z2146,Z2146⟩,⟨(R u113 Z2934 113),(R Z7233 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z574,Z4316,Z574,Z574⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5235,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2279,Z6546,Z2279,Z2279⟩,⟨Z3234,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7629 u128 128),(R u1 Z38 1)⟩,⟨(R u20 Z1009 20),Z4801,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1825,Z5593,Z1825,Z1825⟩,⟨(R u49 Z2505 49),Z6839,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3847,Z270,Z270⟩,⟨Z1215,Z4972,Z1215,Z1215⟩,⟨Z1967,(R (R Z6042 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2753,(R (R Z7077 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z469,(R (R Z4132 u14 14) u78 78),Z469,Z469⟩,⟨Z1419,(R (R Z5118 u14 14) u78 78),Z1419,Z1419⟩,⟨Z2187,(R (R Z6326 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z2988 124),Z7273,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4442,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1590 93),Z5271,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2310 45),(R Z6650 u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3333,(R (R Z7466 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R Z7660 u88 88),(R u65 Z69 65)⟩,⟨Z1114,Z4833,Z1114,Z1114⟩,⟨Z1847,Z5662,Z1847,Z1847⟩,⟨(R u49 Z2527 49),(R Z6868 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3886,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1329,Z5003,Z1329,Z1329⟩,⟨(R u39 Z2002 39),(R Z6122 u88 88),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2776 120),(R (R Z7117 u88 88) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z513,(R (R Z4152 u14 14) u78 78),Z513,Z513⟩,⟨(R Z1460 u84 84),(R (R Z5143 u14 14) u78 78),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2222,(R Z6402 u88 88),Z2222,Z2222⟩,⟨(R u124 Z3032 124),Z7362,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4550,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5436,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2334 45),Z6755,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3422,Z7490,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,Z7733,(R u65 Z118 65)⟩,⟨Z1148,(R (R Z4904 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1864,Z5720,Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z354,Z4006,Z354,Z354⟩,⟨Z1360,(R (R Z5059 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u120 Z2072 120),Z6190,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2869 120),(R (R Z7192 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z550,(R (R Z4188 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1489 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2249,(R Z6466 u88 88),Z2249,Z2249⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7421 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4672,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1730,Z5480,Z1730,Z1730⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6784 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3534,Z7518,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7578,(R u65 Z23 65)⟩,⟨(R u20 Z997 20),(R (R Z4762 u14 14) u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1812 u103 103),Z5541,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2482 u128 128),(R Z6818 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z190 u84 84),Z3767,Z7777,(R Z190 u84 84)⟩,⟨(R Z1197 u88 88),Z4936,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1940,Z5974,Z1940,Z1940⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6994,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4080,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1406,(R (R Z5102 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2156,(R (R Z6298 u16 16) u80 80),Z2156,Z2156⟩,⟨Z2966,Z7238,Z2966,Z2966⟩⟩,⟨⟨Z581,Z4332,Z581,Z581⟩,⟨(R u29 Z1556 29),Z5242,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2283,Z6574,Z2283,Z2283⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7447 u16 16) u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z7637 u88 88),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z4806,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z5607,Z1829,Z1829⟩,⟨(R u113 Z2510 113),(R Z6847 u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z3856,Z285,Z285⟩,⟨(R u93 Z1281 93),Z4979,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,(R Z6054 u88 88),Z1974,Z1974⟩,⟨(R (R Z2758 u56 56) u62 62),Z7082,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z488,(R (R Z4138 u14 14) u78 78),Z488,Z488⟩,⟨(R u20 Z1427 20),(R (R Z5126 u14 14) u78 78),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2197,(R (R (R Z6345 u16 16) u80 80) u128 128),Z2197,Z2197⟩,⟨Z2999,(R (R Z7296 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z617 u80 80),Z4472,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1594 93),Z5297,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2315 109),Z6715,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3341,(R (R Z7472 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R Z7668 u88 88),Z88⟩,⟨Z1121,Z4840,Z1121,Z1121⟩,⟨Z1852,Z5673,Z1852,Z1852⟩,⟨(R u49 Z2532 49),(R Z6882 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z331,Z3976,Z331,Z331⟩,⟨Z1342,Z5011,Z1342,Z1342⟩,⟨(R u39 Z2032 39),Z6138,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2787,(R (R Z7173 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z522,(R (R Z4162 u14 14) u78 78),Z522,Z522⟩,⟨(R u29 Z1471 29),(R (R Z5151 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2235,Z6418,Z2235,Z2235⟩,⟨Z3044,(R (R Z7398 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4564,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z5445,Z1659,Z1659⟩,⟨(R u109 Z2360 109),Z6761,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3460,Z7497,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,Z7739,(R u65 Z128 65)⟩,⟨Z1155,(R (R Z4909 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1868,Z5737,Z1868,Z1868⟩,⟨(R u49 Z2589 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z360,Z4012,Z360,Z360⟩,⟨Z1380,(R (R Z5063 u14 14) u78 78),Z1380,Z1380⟩,⟨(R Z2078 u103 103),Z6218,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7199 u16 16) u80 80),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z557,Z4202,Z557,Z557⟩,⟨(R u93 Z1494 93),Z5213,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2257,(R Z6486 u88 88),Z2257,Z2257⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (R Z7426 u16 16) u80 80) u88 88),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z936,Z4734,Z936,Z936⟩,⟨Z1736,Z5498,Z1736,Z1736⟩,⟨(R u109 Z2412 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3540,(R Z7530 u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z7590,(R u65 Z27 65)⟩,⟨(R u20 Z1001 20),Z4770,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1817 u103 103),Z5550,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6822 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,(R Z7802 u128 128),(R u1 Z195 1)⟩,⟨(R u20 Z1202 20),Z4955,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1946,Z5994,Z1946,Z1946⟩,⟨(R u49 Z2682 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4096,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1410,(R (R Z5106 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2162,(R (R Z6309 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u124 Z2975 124),Z7249,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4350,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1566 29),Z5249,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2288 124),Z6590,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3274,(R (R Z7453 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z61,Z3647,(R Z7644 u88 88),Z61⟩,⟨(R u93 Z1083 93),Z4814,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,Z5620,Z1833,Z1833⟩,⟨(R u113 Z2515 113),(R Z6855 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3868,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1293 93),Z4985,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1983 39),Z6073,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2764 120),(R Z7095 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z501,(R (R Z4143 u14 14) u78 78),Z501,Z501⟩,⟨(R u124 Z1443 124),(R (R Z5131 u14 14) u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2205,Z6358,Z2205,Z2205⟩,⟨(R Z3022 u60 60),(R (R Z7305 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4518,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1627 u16 16),Z5420,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2321 109),(R Z6730 u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3373,(R (R Z7481 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,Z7688,(R u1 Z92 1)⟩,⟨Z1139,Z4850,Z1139,Z1139⟩,⟨Z1856,Z5693,Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6903,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,Z3983,Z343,Z343⟩,⟨Z1349,Z5022,Z1349,Z1349⟩,⟨(R u39 Z2039 39),Z6162,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2817 120),Z7180,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z541,(R (R Z4167 u14 14) u78 78),Z541,Z541⟩,⟨(R u29 Z1475 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2239,Z6442,Z2239,Z2239⟩,⟨(R u124 Z3082 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4595,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2383 45),Z6772,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,(R Z7503 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3737,Z7746,(R u20 Z155 20)⟩,⟨Z1170,(R (R Z4914 u14 14) u78 78),Z1170,Z1170⟩,⟨(R u45 Z1880 45),Z5756,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2604 113),(R Z6947 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z369,Z4027,Z369,Z369⟩,⟨Z1384,(R (R Z5068 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u45 Z2090 45),Z6238,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z7203 u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z562,Z4216,Z562,Z562⟩,⟨(R u29 Z1501 29),Z5223,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2268 u60 60),Z6502,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4740,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1751,Z5516,Z1751,Z1751⟩,⟨(R Z2433 u103 103),(R Z6794 u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3564,Z7546,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R Z7611 u128 128),(R u65 Z31 65)⟩,⟨(R u20 Z1005 20),Z4775,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1821,Z5567,Z1821,Z1821⟩,⟨(R u49 Z2496 49),Z6830,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u20 Z1207 20),Z4967,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1951,Z6014,Z1951,Z1951⟩,⟨(R u113 Z2720 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4123 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R (R Z5114 u14 14) u78 78),Z1414,Z1414⟩,⟨Z2183,(R (R Z6318 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7258,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z600,Z4422,Z600,Z600⟩,⟨(R u93 Z1580 93),Z5262,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2299 45),Z6622,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,(R (R Z7459 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,(R Z7652 u88 88),(R u65 Z65 65)⟩,⟨Z1098,Z4821,Z1098,Z1098⟩,⟨Z1837,Z5646,Z1837,Z1837⟩,⟨(R u113 Z2521 113),Z6863,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3882,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1321,Z4993,Z1321,Z1321⟩,⟨(R u39 Z1996 39),Z6106,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2772 120),(R Z7109 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z509,(R (R Z4147 u14 14) u78 78),Z509,Z509⟩,⟨Z1451,(R (R Z5138 u14 14) u78 78),Z1451,Z1451⟩,⟨Z2212,Z6378,Z2212,Z2212⟩,⟨(R u124 Z3028 124),Z7345,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4528,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1631 u16 16),Z5430,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6750,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3394,(R (R Z7486 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,Z7705,(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),Z4869,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1860,Z5710,Z1860,Z1860⟩,⟨(R u113 Z2556 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3995,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1356,Z5041,Z1356,Z1356⟩,⟨Z2048,Z6178,Z2048,Z2048⟩,⟨Z2828,(R Z7187 u128 128),Z2828,Z2828⟩⟩,⟨⟨Z545,(R (R Z4172 u14 14) u78 78),Z545,Z545⟩,⟨(R u93 Z1484 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,(R Z6457 u88 88),Z2243,Z2243⟩,⟨(R u124 Z3092 124),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z908,Z4620,Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5468,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6780 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3512,(R Z7510 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3756,(R Z7753 u128 128),(R u20 Z161 20)⟩,⟨Z1186,Z4922,Z1186,Z1186⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R Z6959 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z376,Z4048,Z376,Z376⟩,⟨Z1389,(R (R Z5090 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u109 Z2122 109),Z6257,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R Z7227 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,Z4231,Z567,Z567⟩,⟨(R u93 Z1528 93),Z5228,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u124 Z2274 124),Z6534,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7435 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z988,(R (R Z4753 u14 14) u78 78),Z988,Z988⟩,⟨Z1761,Z5523,Z1761,Z1761⟩,⟨Z2456,(R Z6805 u128 128),Z2456,Z2456⟩,⟨Z3570,Z7553,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7571 u88 88),(R u65 Z20 65)⟩,⟨(R u20 Z994 20),(R (R Z4758 u14 14) u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1789,Z5535,Z1789,Z1789⟩,⟨(R Z2461 u16 16),Z6811,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z185,Z3762,Z7774,Z185⟩,⟨Z1193,Z4928,Z1193,Z1193⟩,⟨Z1937,Z5856,Z1937,Z1937⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6976 u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z386,Z4062,Z386,Z386⟩,⟨Z1400,(R (R Z5096 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2150,(R Z6289 u128 128),Z2150,Z2150⟩,⟨(R Z2942 u125 125),(R Z7234 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z575,Z4322,Z575,Z575⟩,⟨Z1553,Z5236,Z1553,Z1553⟩,⟨(R u124 Z2280 124),Z6554,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3235,(R (R Z7444 u16 16) u80 80),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R Z7633 u88 88),(R u1 Z39 1)⟩,⟨(R u20 Z1010 20),Z4802,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1826,Z5597,Z1826,Z1826⟩,⟨(R u113 Z2506 113),Z6840,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3852,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u20 Z1218 20),Z4973,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1971,Z6045,Z1971,Z1971⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7078 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z473,(R (R Z4134 u14 14) u78 78),Z473,Z473⟩,⟨(R u20 Z1421 20),(R (R Z5120 u14 14) u78 78),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2188,(R (R Z6330 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u126 Z2989 126),(R Z7277 u128 128),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z614 u80 80),Z4446,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1591 93),Z5278,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2312 45),Z6658,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3335,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z7661 u88 88),(R u65 Z70 65)⟩,⟨Z1116,Z4837,Z1116,Z1116⟩,⟨Z1848,Z5663,Z1848,Z1848⟩,⟨(R u49 Z2528 49),(R Z6873 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3888,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1330,Z5005,Z1330,Z1330⟩,⟨(R u39 Z2003 39),Z6126,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u126 Z2777 126),Z7124,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z517,(R (R Z4154 u14 14) u78 78),Z517,Z517⟩,⟨(R u29 Z1468 29),(R (R Z5147 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2225,Z6406,Z2225,Z2225⟩,⟨(R u124 Z3033 124),Z7364,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4551,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5438,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2356 109),Z6756,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3430,Z7492,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,Z7734,(R u65 Z125 65)⟩,⟨Z1149,(R (R Z4906 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1865,Z5724,Z1865,Z1865⟩,⟨(R u49 Z2577 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z356,Z4008,Z356,Z356⟩,⟨Z1362,(R (R Z5060 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u120 Z2073 120),Z6198,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2872 120),(R (R Z7193 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z551,Z4194,Z551,Z551⟩,⟨(R u93 Z1490 93),Z5208,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2251,(R Z6470 u88 88),Z2251,Z2251⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z932 u84 84),Z4676,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1733,Z5489,Z1733,Z1733⟩,⟨(R u45 Z2398 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3536,Z7522,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,Z7581,(R u65 Z24 65)⟩,⟨(R u20 Z998 20),(R (R Z4763 u14 14) u78 78),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1813 u103 103),Z5542,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6819 u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z191 u84 84),Z3773,(R Z7781 u128 128),(R Z191 u84 84)⟩,⟨(R Z1198 u88 88),Z4952,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1941,Z5978,Z1941,Z1941⟩,⟨(R u124 Z2668 124),Z7016,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4084,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1407,(R (R Z5103 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2157,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2157,Z2157⟩,⟨(R (R Z2968 u60 60) u62 62),Z7240,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z585,Z4336,Z585,Z585⟩,⟨(R u29 Z1557 29),Z5246,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u124 Z2284 124),Z6575,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7450 u16 16) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z7638 u88 88),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z4808,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5608,Z1830,Z1830⟩,⟨(R u113 Z2512 113),Z6848,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z286,Z3857,Z286,Z286⟩,⟨(R u93 Z1286 93),Z4980,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z6062,Z1975,Z1975⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7083 u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z489,(R (R Z4139 u14 14) u78 78),Z489,Z489⟩,⟨(R u20 Z1430 20),(R (R Z5127 u14 14) u78 78),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2198,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2198,Z2198⟩,⟨Z3011,(R (R Z7298 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4492,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),Z5298,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2317 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,(R (R (R Z7473 u16 16) u80 80) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R (R Z7672 u88 88) u128 128),(R u1 Z89 1)⟩,⟨Z1127,Z4842,Z1127,Z1127⟩,⟨Z1853,Z5674,Z1853,Z1853⟩,⟨(R u113 Z2549 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z332,(R (R Z3978 u14 14) u78 78),Z332,Z332⟩,⟨Z1344,Z5012,Z1344,Z1344⟩,⟨(R u39 Z2034 39),Z6142,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u39 Z2801 39),Z7174,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z531,(R (R Z4163 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1472 29),(R (R Z5152 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,⟨Z3051,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4568,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6764 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3462,(R Z7500 u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,(R Z7740 u128 128),(R u65 Z129 65)⟩,⟨Z1158,(R (R Z4910 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1869,Z5738,Z1869,Z1869⟩,⟨(R u49 Z2591 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z363,Z4015,Z363,Z363⟩,⟨Z1381,(R (R Z5064 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2083,(R (R Z6233 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7200 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z559,Z4204,Z559,Z559⟩,⟨(R u93 Z1496 93),Z5215,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2260,(R (R Z6490 u88 88) u128 128),Z2260,Z2260⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z7427 u16 16) u80 80) u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u20 Z941 20),Z4736,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1737,Z5510,Z1737,Z1737⟩,⟨(R u109 Z2420 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3542,Z7532,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7596 u128 128),(R u65 Z28 65)⟩,⟨(R u20 Z1002 20),Z4771,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1818,Z5552,Z1818,Z1818⟩,⟨(R u49 Z2490 49),(R Z6823 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,Z7806,(R u65 Z221 65)⟩,⟨Z1203,Z4957,Z1203,Z1203⟩,⟨Z1947,Z5998,Z1947,Z1947⟩,⟨(R u113 Z2708 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4100,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,(R (R Z5108 u14 14) u78 78),Z1411,Z1411⟩,⟨Z2170,(R (R Z6310 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u124 Z2976 124),Z7250,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z593,Z4366,Z593,Z593⟩,⟨(R u29 Z1567 29),Z5253,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2290,Z6594,Z2290,Z2290⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R Z7454 u16 16) u80 80),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R Z7645 u88 88),(R u65 Z62 65)⟩,⟨Z1091,Z4815,Z1091,Z1091⟩,⟨Z1834,Z5624,Z1834,Z1834⟩,⟨(R u113 Z2516 113),Z6856,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z296,Z3875,Z296,Z296⟩,⟨(R u93 Z1299 93),Z4986,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1984 39),Z6075,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u126 Z2768 126),(R Z7106 u128 128),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4144 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1445,(R (R Z5132 u14 14) u78 78),Z1445,Z1445⟩,⟨Z2209,Z6362,Z2209,Z2209⟩,⟨(R Z3023 u60 60),(R (R (R Z7306 u16 16) u80 80) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z724,Z4520,Z724,Z724⟩,⟨Z1628,Z5424,Z1628,Z1628⟩,⟨(R u109 Z2322 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,Z7689,(R u1 Z99 1)⟩,⟨Z1140,Z4852,Z1140,Z1140⟩,⟨Z1857,Z5697,Z1857,Z1857⟩,⟨(R u113 Z2553 113),(R Z6905 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z347,Z3984,Z347,Z347⟩,⟨Z1352,Z5023,Z1352,Z1352⟩,⟨Z2041,(R (R Z6173 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u120 Z2818 120),Z7182,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z542,(R (R Z4168 u14 14) u78 78),Z542,Z542⟩,⟨(R u29 Z1476 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2240,(R Z6446 u128 128),Z2240,Z2240⟩,⟨(R u124 Z3086 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4596,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6773,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3467,(R Z7505 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3738,(R Z7747 u128 128),(R u20 Z158 20)⟩,⟨Z1171,(R (R Z4915 u14 14) u78 78),Z1171,Z1171⟩,⟨(R u109 Z1905 109),Z5760,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6948,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z372,Z4028,Z372,Z372⟩,⟨Z1385,(R (R Z5072 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u109 Z2110 109),Z6242,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2893,Z7204,Z2893,Z2893⟩⟩,⟨⟨Z563,Z4219,Z563,Z563⟩,⟨(R u29 Z1502 29),Z5224,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2269,Z6518,Z2269,Z2269⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z984 u84 84),Z4742,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1755,Z5520,Z1755,Z1755⟩,⟨Z2435,Z6795,Z2435,Z2435⟩,⟨Z3566,Z7547,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,Z7612,(R u65 Z32 65)⟩,⟨(R u20 Z1006 20),Z4777,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1822,Z5571,Z1822,Z1822⟩,⟨(R u49 Z2497 49),Z6831,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1209,Z4968,Z1209,Z1209⟩,⟨Z1956,Z6022,Z1956,Z1956⟩,⟨(R Z2731 u125 125),(R (R Z7073 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4124 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1415 20),(R (R Z5115 u14 14) u78 78),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2184,(R (R Z6321 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7259,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z605,Z4426,Z605,Z605⟩,⟨(R u93 Z1581 93),Z5267,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2305 45),(R Z6625 u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3324,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R Z7653 u88 88),(R u65 Z66 65)⟩,⟨Z1107,Z4825,Z1107,Z1107⟩,⟨Z1838,Z5653,Z1838,Z1838⟩,⟨(R u49 Z2523 49),Z6864,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨Z1322,Z4995,Z1322,Z1322⟩,⟨(R u39 Z1998 39),(R (R Z6110 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2773 120),(R Z7110 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4148 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u124 Z1452 124),(R (R Z5139 u14 14) u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2214,Z6386,Z2214,Z2214⟩,⟨(R u124 Z3029 124),Z7353,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4532,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1632 u16 16),Z5431,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2329,(R Z6752 u88 88),Z2329,Z2329⟩,⟨Z3395,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,Z7706,(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),Z4875,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1861,Z5716,Z1861,Z1861⟩,⟨(R u113 Z2557 113),(R Z6920 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3996,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1357,Z5042,Z1357,Z1357⟩,⟨(R u120 Z2068 120),Z6182,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2831,(R (R Z7188 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z546,(R (R Z4185 u14 14) u78 78),Z546,Z546⟩,⟨(R u93 Z1485 93),(R (R Z5177 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,(R Z6458 u88 88),Z2244,Z2244⟩,⟨(R u124 Z3093 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z927,Z4652,Z927,Z927⟩,⟨Z1712,Z5472,Z1712,Z1712⟩,⟨(R u45 Z2394 45),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3528,(R (R Z7511 u88 88) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z163,Z3758,Z7757,Z163⟩,⟨Z1187,Z4923,Z1187,Z1187⟩,⟨Z1925,Z5782,Z1925,Z1925⟩,⟨(R u113 Z2615 113),(R Z6971 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4050 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1391,(R (R Z5091 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u109 Z2128 109),Z6258,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),(R Z7228 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z568,Z4232,Z568,Z568⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5229,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u124 Z2276 124),Z6535,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3211,(R (R Z7437 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4754 u14 14) u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1762,Z5526,Z1762,Z1762⟩,⟨(R Z2457 u16 16),(R Z6806 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3572,(R Z7556 u128 128),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29093 ok29093)
