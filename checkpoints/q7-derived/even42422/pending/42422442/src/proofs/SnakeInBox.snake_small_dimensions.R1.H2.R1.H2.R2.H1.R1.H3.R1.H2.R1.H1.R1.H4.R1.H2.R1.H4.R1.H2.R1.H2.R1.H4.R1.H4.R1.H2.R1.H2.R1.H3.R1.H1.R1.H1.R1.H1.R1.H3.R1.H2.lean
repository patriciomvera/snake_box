import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s40032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528440279127) (lf 135252279214136) (lf 57349)) (node (lf 88859811120682653817520134) (lf 1335363) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 109960827043856) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 9298059832039456702516) (lf 6510321741) (lf 6510321741))) (node (node (lf 22541129293831) (lf 139104664527069) (lf 118760544075846) (lf 22541129293831)) (node (lf 130303739076749) (lf 13422362691) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754491495030974873608) (lf 11274911784) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1876069) (lf 91268592222216) (lf 1876069) (lf 1876069))) (node (node (lf 96217938927759) (lf 3260709) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702859493557) (lf 878301994438541356) (lf 134702859493557) (lf 134702859493557)) (node (lf 62127843418185) (lf 116561655005256) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449976939) (lf 135249326424076) (lf 7449976939) (lf 7449976939))) (node (node (lf 963870386419851410) (lf 3359063) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 136901614297257) (lf 1144019866924638272) (lf 136901614297257) (lf 136901614297257)) (node (lf 65426915254295) (lf 8855247895680004816936) (lf 65426915254295) (lf 65426915254295)) (node (lf 13577312605488510992464) (lf 129752439291926) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1597579) (lf 136905775308983) (lf 127557308317776) (lf 1597579)) (node (lf 57727112241189) (lf 878301992559493136) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728707) (lf 9150368766067990708240) (lf 1728707) (lf 1728707)) (node (lf 8523620447) (lf 8855392018564662329398) (lf 8523620447) (lf 8523620447))) (node (node (lf 900799099506311300) (lf 1148553160883421374) (lf 135255500439656) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 15033983072) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906121) (lf 123156845821996) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225023080250851336) (lf 3424565) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 65424767508519) (lf 1144008871808360492) (lf 65424767508519) (lf 65424767508519)) (node (lf 1080987069898621072) (lf 131955623329876) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129722466349) (lf 114358739402766) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12819095695) (lf 3473761) (lf 12819095695) (lf 12819095695)) (node (lf 1564861) (lf 123156241842252) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571222) (lf 9371729710346070769708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13651122103080490516530) (lf 108862657576996) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 10000343173) (lf 66528440393785) (lf 2015350) (lf 10000343173)) (node (lf 101716168319113) (lf 1134986279256612880) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839069255) (lf 1080943082922934288) (lf 5839069255) (lf 5839069255)) (node (lf 12986944728738600517712) (lf 1080973869248512072) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5167489035) (lf 3178761) (lf 5167489035) (lf 5167489035)) (node (lf 7717953587) (lf 17047249022) (lf 7717953587) (lf 7717953587)) (node (lf 59928551710733) (lf 139649654702126) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 78074720927756) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 3473729) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 963869287243235380) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 138555109113976) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135039063399415980) (lf 9002758786880050085908) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 352291) (lf 3375473) (lf 352291) (lf 352291)) (node (lf 8389107757) (lf 1135023662652096579) (lf 8389107757) (lf 8389107757)) (node (lf 12691900403601495457864) (lf 963864884029259820) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528305913909) (lf 114360215797796) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 4764852231) (lf 136905775325369) (lf 108864805060676) (lf 4764852231)) (node (lf 11745452171) (lf 11678277678) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 105563719991326) (lf 48933703852103) (lf 48933703852103)) (node (lf 106994141370981130044981282) (lf 9298276022413756923988) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3277079) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 1135014319085289502) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322848423588385046542) (lf 117659958689846) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 132506789404841) (lf 114358605185036) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 116560313360516) (lf 3440973) (lf 116560313360516) (lf 116560313360516)) (node (lf 31339772813353) (lf 1116992771199623222) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007239381) (lf 9371756724247253647390) (lf 134705007239381) (lf 134705007239381)) (node (lf 7449927727) (lf 7674737328758622568468) (lf 7449927727) (lf 7449927727))) (node (node (lf 125905692598437) (lf 3219847) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 1135043456478969976) (lf 4228243487) (lf 4228243487)) (node (lf 778333) (lf 9150539919346505515054) (lf 778333) (lf 778333)) (node (lf 139104933028021) (lf 107763280150566) (lf 139104933028021) (lf 139104933028021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975162455) (lf 127556503011396) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 13087408144) (lf 127005338443943) (lf 127005338443943)) (node (lf 175926223011896) (lf 123154966773776) (lf 175926223011896) (lf 175926223011896)) (node (lf 8389369941) (lf 1008905279020564532) (lf 8389369941) (lf 8389369941))) (node (node (lf 9740205138888510980100) (lf 139104060407996) (lf 8707836094666878156880) (lf 9740205138888510980100)) (node (lf 1062952877763674252) (lf 622659) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311039013063) (lf 131952670539816) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258149) (lf 101164197019656) (lf 7047258149) (lf 7047258149))) (node (node (lf 711647915559436422) (lf 3260711) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702859460757) (lf 107213927055404) (lf 134702859460757) (lf 134702859460757)) (node (lf 62127843418129) (lf 136352864600136) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943819) (lf 91268994875406) (lf 16040943819) (lf 16040943819))) (node (node (lf 156136825651220) (lf 3211609) (lf 156136825651220) (lf 156136825651220)) (node (lf 136902151184553) (lf 954873085252239432) (lf 136902151184553) (lf 136902151184553)) (node (lf 65426780905495) (lf 8855301938875533361192) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 101165136543766) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1089541) (lf 140204310323415) (lf 135253889826896) (lf 1089541)) (node (lf 31338833158153) (lf 79169938022416) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412128261) (lf 8855247882485865283600) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376054815) (lf 900825483691229248) (lf 6376054815) (lf 6376054815))) (node (node (lf 900812294115631236) (lf 3219847) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 105015105872015) (lf 16107724912) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262138234951729288) (lf 139649520484396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986815079) (lf 7674737322161552801800) (lf 7986815079) (lf 7986815079))) (node (node (lf 14026940559) (lf 3473719) (lf 14026940559) (lf 14026940559)) (node (lf 65424633159703) (lf 963877534318641198) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718232147) (lf 123159664394326) (lf 7718232147) (lf 7718232147)) (node (lf 110016382146554406048989228) (lf 6051207677487115059220) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12953313425) (lf 3162467) (lf 12953313425) (lf 12953313425)) (node (lf 1564843) (lf 136352529055820) (lf 1564843) (lf 1564843)) (node (lf 1777753) (lf 7822230229749414133804) (lf 1777753) (lf 1777753)) (node (lf 16577880275) (lf 130852890460196) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074117765) (lf 66528306077753) (lf 108863999754296) (lf 11074117765)) (node (lf 828755251310133384) (lf 1144021517400522768) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023060679) (lf 9298113855443775946768) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401323098192) (lf 1080980466318344268) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 42334217707533) (lf 3244301) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282405043) (lf 878300893987373086) (lf 12282405043) (lf 12282405043)) (node (lf 59928551661581) (lf 12080218164) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 7969660049559096819724) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 1116991671687995444) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972254741) (lf 7084306415907579953182) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211051) (lf 129752305074196) (lf 7584211051) (lf 7584211051))) (node (node (lf 1400995) (lf 3506547) (lf 1400995) (lf 1400995)) (node (lf 16980123837) (lf 1117010368419266646) (lf 16980123837) (lf 16980123837)) (node (lf 136903762043093) (lf 8855392013067104190508) (lf 136903762043093) (lf 136903762043093)) (node (lf 112434676557187077582258228) (lf 129753378816036) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 9597689991) (lf 136904835801273) (lf 8560262135479863541828) (lf 9597689991)) (node (lf 59926403964965) (lf 12080930868) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 117658348077086) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 9298240000213807661152) (lf 1876163) (lf 1876163))) (node (node (lf 25840603750411) (lf 3473693) (lf 25840603750411) (lf 25840603750411)) (node (lf 93089501971846011145191444) (lf 774711505823563816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 138550679928886) (lf 1712209) (lf 1712209)) (node (lf 132506789388489) (lf 101164465455116) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 30238650327047) (lf 3359055) (lf 30238650327047) (lf 30238650327047)) (node (lf 66524279136297) (lf 1144014371850010678) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704470204565) (lf 9150449838557864919070) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203907735783) (lf 114359142055956) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 125906229502117) (lf 3441021) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 1144050653250650179) (lf 12953575599) (lf 12953575599)) (node (lf 778315) (lf 7379517383576880857140) (lf 778315) (lf 778315)) (node (lf 139104664461525) (lf 114360350015526) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 1335429) (lf 140204444672243) (lf 114362497499206) (lf 1335429)) (node (lf 6715398561535624495238) (lf 774698305241579536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1597507) (lf 139647641436176) (lf 1597507) (lf 1597507)) (node (lf 1024093) (lf 9298122882434240004148) (lf 1024093) (lf 1024093))) (node (node (lf 9740205152083120300036) (lf 1720444884563640382) (lf 127557308317776) (lf 9740205152083120300036)) (node (lf 25841409253391) (lf 14228676692) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502125705) (lf 95669054717996) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 118756383326216) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 3457325) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 1008900885470511148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353737) (lf 14362001484) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727060930667) (lf 118756785979406) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1288063580368977934) (lf 3440987) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1116998273120780456) (lf 1080973874818842696) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 135804250415303) (lf 8855337967672552390696) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587536) (lf 8707800033984021921814) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 4630585349) (lf 9372063017957968363734) (lf 135254426697816) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 963859940119330832) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 97926681115943859833552900) (lf 819734302119346192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321431) (lf 9371846814931498893376) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476770955) (lf 3326211) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 16644595832) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 630859) (lf 109962840309806) (lf 630859) (lf 630859)) (node (lf 7449927719) (lf 8560226073697495678984) (lf 7449927719) (lf 7449927719))) (node (node (lf 14026940553) (lf 3391803) (lf 14026940553) (lf 14026940553)) (node (lf 93696104703966975552176150) (lf 1144021519413788718) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309199059) (lf 139652339056726) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639725) (lf 9076473705580984451092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12886196368) (lf 3342691) (lf 12886196368) (lf 12886196368)) (node (lf 4362575925) (lf 139648916504652) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348809) (lf 7379562415175108132908) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 7305739405685070168100) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221798021) (lf 113643491687329514818043960) (lf 118759604551736) (lf 13221798021)) (node (lf 1044936279962452104) (lf 13087522846) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1035937878814244998) (lf 9372026932528314974224) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101305041) (lf 1080981565829988428) (lf 15101305041) (lf 15101305041))) (node (node (lf 81000834017446539126980612) (lf 3457297) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308953267) (lf 900806791725080606) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939107644646129676) (lf 131953475846196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243881) (lf 8707601870102859120652) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10182981059645083369476) (lf 3342661) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 878307492667850806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 6641611579735509680158) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856897071) (lf 7231952420594004721684) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 24741763391493) (lf 3309941) (lf 24741763391493) (lf 24741763391493)) (node (lf 1564735) (lf 1144031961552699459) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 9372080991117006307372) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104933028083) (lf 107763280150566) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 10134610055) (lf 9187586568371679461560) (lf 127556503011396) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 12215148598) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745221) (lf 138549069316126) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892547) (lf 81372987424776) (lf 1892547) (lf 1892547))) (node (node (lf 2080497671) (lf 3408159) (lf 2080497671) (lf 2080497671)) (node (lf 101716973740197) (lf 900812295390167080) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448785) (lf 116561118134336) (lf 5436448785) (lf 5436448785)) (node (lf 136905372803273) (lf 108861046964236) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10256777044238822162438) (lf 3539279) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524816023593) (lf 900827140743299136) (lf 66524816023593) (lf 66524816023593)) (node (lf 9002984002601856041108) (lf 9372026940224896368670) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773452463) (lf 9002749780780306956310) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8412526040113757855906) (lf 3359103) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 1144052856904466556) (lf 12819292319) (lf 12819292319)) (node (lf 1810643) (lf 864790089602433076) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 134151559610406) (lf 9298276040563618513108) (lf 9298276040563618513108))))) (node (node (node (node (lf 1335431) (lf 140204444672215) (lf 130855172161606) (lf 1335431)) (node (lf 8486322024707295297670) (lf 810727102260609040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 9371720687753653223440) (lf 680003) (lf 680003)) (node (lf 138553499295956) (lf 7379562420672666271798) (lf 138553499295956) (lf 138553499295956))) (node (node (lf 110510650499205) (lf 140204243271902) (lf 135253889826896) (lf 110510650499205)) (node (lf 11142112669538808283150) (lf 14362894422) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595131529) (lf 109962706092076) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 134149546344456) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 3506479) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 1116999921515298860) (lf 1499191) (lf 1499191)) (node (lf 131956429430984) (lf 16912449612) (lf 131956429430984) (lf 131956429430984)) (node (lf 59930564993069) (lf 135249460641806) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10551960982613777367054) (lf 3318163) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 516147) (lf 1144024264971190339) (lf 516147) (lf 516147)) (node (lf 122609976533143) (lf 1080956277062467624) (lf 122609976533143) (lf 122609976533143)) (node (lf 1990771) (lf 91270471270436) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483200005) (lf 9372063017957162926262) (lf 134156257230956) (lf 2483200005)) (node (lf 128104447402149) (lf 1080943082922860560) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026930679425286276) (lf 900799095412162576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 14967038111) (lf 1116998268757835840) (lf 14967038111) (lf 14967038111))) (node (node (lf 909820592747806859) (lf 3482023) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8781505959233624260750) (lf 16913031292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921925) (lf 123156980039726) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040927463) (lf 127552476479496) (lf 16040927463) (lf 16040927463))) (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 98961147322420) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309182611) (lf 139653010145376) (lf 16309182611) (lf 16309182611)) (node (lf 139104127590573) (lf 8707601874500905631764) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15033958544) (lf 3359083) (lf 15033958544) (lf 15033958544)) (node (lf 4094074925) (lf 1080980471888609364) (lf 4094074925) (lf 4094074925)) (node (lf 66526963769429) (lf 8855301941074556616748) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867109) (lf 7969876235535350530084) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 1543577607) (lf 136905775554777) (lf 135252279214136) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 11544059948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 94568603549726) (lf 44535120453701) (lf 44535120453701)) (node (lf 942181) (lf 1144037459110920268) (lf 942181) (lf 942181))) (node (node (lf 79174300680324) (lf 3293461) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339638579237) (lf 963857187447791646) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449698375) (lf 105565330604086) (lf 7449698375) (lf 7449698375)) (node (lf 108807456308923179341512744) (lf 8781397853597086302220) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 116558232961156) (lf 3375433) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 963870386754863158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771155) (lf 8855220868584682405918) (lf 134704738771155) (lf 134704738771155)) (node (lf 8523735147) (lf 101165002326036) (lf 8523735147) (lf 8523735147))) (node (node (lf 88255274414891845003001860) (lf 3424633) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523358271) (lf 1135039058432458864) (lf 8523358271) (lf 8523358271)) (node (lf 1008925627905638600) (lf 8855337970971087274030) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664576181) (lf 129753513033766) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13355901063) (lf 1711436585663037532) (lf 8560226107782356140102) (lf 13355901063)) (node (lf 95119232770189) (lf 12886237248) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 98967321215016) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 82472499068936) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 3522847) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573477) (lf 1144021519011135528) (lf 134702322573477) (lf 134702322573477)) (node (lf 7584096337) (lf 136352327729216) (lf 7584096337) (lf 7584096337)) (node (lf 9150666052579048063176) (lf 9002983962463372509196) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 118208171532423) (lf 3375445) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974313) (lf 1080969471201927232) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106587207) (lf 7379472340983537303592) (lf 48934106587207) (lf 48934106587207)) (node (lf 1144046262788374702) (lf 91269531746326) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1368103) (lf 3473791) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 95667175669776) (lf 17114325151) (lf 17114325151)) (node (lf 1728715) (lf 900818886621462580) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 118759604551736) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 155653) (lf 66528440148023) (lf 1507384) (lf 155653)) (node (lf 88859811120685952352403462) (lf 9663963152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 9664299024) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389402717) (lf 9371846808334429126708) (lf 8389402717) (lf 8389402717))) (node (node (lf 40133315338247) (lf 139104597410012) (lf 129755660517446) (lf 40133315338247)) (node (lf 846771849111306380) (lf 13423370312) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455614661) (lf 116559507521576) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 7969741112153366380552) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911371) (lf 3309861) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 878307491996762156) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535388905489) (lf 117661166649416) (lf 44535388905489) (lf 44535388905489)) (node (lf 13355938164705535279146) (lf 81373390077966) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 963870385950048390) (lf 3408215) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288703145) (lf 1144021520621748288) (lf 106115288703145) (lf 106115288703145)) (node (lf 65426781003847) (lf 7379517376979811090472) (lf 65426781003847) (lf 65426781003847)) (node (lf 1657386792662171728) (lf 135249997512726) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 1335443) (lf 140204310421719) (lf 129756331606096) (lf 1335443)) (node (lf 31338833174537) (lf 864770297789153296) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 9297942718657935556624) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 9298113876334496874550) (lf 6510338079) (lf 6510338079))) (node (node (lf 7379454313395251101828) (lf 3162371) (lf 134156257230956) (lf 7379454313395251101828)) (node (lf 91277957943849737030778894) (lf 16107044899) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8560262142083443769540) (lf 131952938975276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547813) (lf 7969876220142187741192) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080250834952) (lf 3359031) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424767508503) (lf 1144021519279570988) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 136353669906516) (lf 1728595) (lf 1728595)) (node (lf 68726792429645) (lf 118756785979406) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14966579343) (lf 3490145) (lf 14966579343) (lf 14966579343)) (node (lf 1548467) (lf 123158389325900) (lf 1548467) (lf 1548467)) (node (lf 9076770979996205891734) (lf 7084360466799689891884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896691) (lf 118758262374436) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074084997) (lf 66528440295513) (lf 7674728341350577111096) (lf 11074084997)) (node (lf 128105521160357) (lf 1135014318145765392) (lf 128105521160357) (lf 128105521160357)) (node (lf 6912925767) (lf 1116971880478769168) (lf 6912925767) (lf 6912925767)) (node (lf 1585320401457348696) (lf 8855392028460266979400) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1140957189) (lf 3211529) (lf 1140957189) (lf 1140957189)) (node (lf 3691405331) (lf 878296495940796446) (lf 3691405331) (lf 3691405331)) (node (lf 59928820162629) (lf 100067638165556) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 6789041407241773760524) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 3506497) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1080962877555081268) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 139654620758136) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135037413930598572) (lf 9076545763175022510100) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 417827) (lf 3408241) (lf 417827) (lf 417827)) (node (lf 1024061) (lf 1135023667417153620) (lf 1024061) (lf 1024061)) (node (lf 12691900407449987481672) (lf 1008900880974053420) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 68727329300533) (lf 8560262117887677497380) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 2617434119) (lf 136905641238745) (lf 7969930296323065118788) (lf 2617434119)) (node (lf 15772016811) (lf 11677491246) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 109961766567966) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 9372062998708729348180) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 3375389) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 1144003926154002462) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054862) (lf 123157516910646) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 136904835915977) (lf 134149814779916) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1237015) (lf 3457357) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 1116999922186387510) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510599237781) (lf 7084369466302363254814) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523735087) (lf 7969885233938512265236) (lf 8523735087) (lf 8523735087))) (node (node (lf 99517145063557) (lf 3375485) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341871) (lf 1135043453861691459) (lf 8523341871) (lf 8523341871)) (node (lf 761939) (lf 9371909855430677545006) (lf 761939) (lf 761939)) (node (lf 136905641205973) (lf 108862791794726) (lf 136905641205973) (lf 136905641205973))))) (node (node (node (node (lf 1106053) (lf 69826975162423) (lf 129755526299716) (lf 1106053)) (node (lf 127005875314855) (lf 711647910458277904) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575609) (lf 131951059927056) (lf 12953575609) (lf 12953575609)) (node (lf 761941) (lf 1080962874132234292) (lf 761941) (lf 761941))) (node (node (lf 79791760605864921497911300) (lf 1139544861982818492) (lf 9002983999846767853648) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 1597516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 136350717116456) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 107761266884616) (lf 7852630117) (lf 7852630117))) (node (node (lf 783705509597364358) (lf 3309863) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322458773) (lf 954857689941966892) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 138551887888456) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943787) (lf 107761669537806) (lf 16040943787) (lf 16040943787))) (node (node (lf 156136825651212) (lf 3277145) (lf 156136825651212) (lf 156136825651212)) (node (lf 864792845495992488) (lf 963880277192015907) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 103367511432038939215151174) (lf 900812289551695912) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107217) (lf 107762206408726) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 872488965) (lf 140204310323383) (lf 1704016) (lf 872488965)) (node (lf 57728185999397) (lf 107212048007184) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926090784102505085681668) (lf 9297969740255699828752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1040479) (lf 7822320312737077985344) (lf 1040479) (lf 1040479))) (node (node (lf 1006739467) (lf 3260675) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746023) (lf 16643981347) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443769480) (lf 98967723868206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274567) (lf 7969885227341442498568) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940489) (lf 3178809) (lf 9731940489) (lf 9731940489)) (node (lf 93694038668630720082395158) (lf 1116999921649516590) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151123) (lf 131955757547606) (lf 5839151123) (lf 5839151123)) (node (lf 110016824868412175078228012) (lf 6124994653782087483412) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 15100797073) (lf 3195235) (lf 15100797073) (lf 15100797073)) (node (lf 1466539) (lf 138549404860492) (lf 1466539) (lf 1466539)) (node (lf 53332287348821) (lf 8264952087519248678956) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880243) (lf 134151425392676) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221601413) (lf 66528305946681) (lf 7969930289725995352120) (lf 13221601413)) (node (lf 1044936279962468516) (lf 10603487262) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118210990497927) (lf 9371900831738748370960) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101321433) (lf 1135023662652096588) (lf 15101321433) (lf 15101321433))) (node (node (lf 3020005381) (lf 3162383) (lf 3020005381) (lf 3020005381)) (node (lf 12148170899) (lf 819744752982736926) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947140) (lf 116560312827956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 82472767504396) (lf 15503777959) (lf 15503777959))) (node (node (lf 3556941843) (lf 3195205) (lf 3556941843) (lf 3556941843)) (node (lf 135801968418967) (lf 1135006073083625524) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327403610133) (lf 9150341752166807830558) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856929839) (lf 130851816718356) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1466531) (lf 3195253) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 1135024764781297750) (lf 12685058221) (lf 12685058221)) (node (lf 123709622509769) (lf 8855446056262632734764) (lf 123709622509769) (lf 123709622509769)) (node (lf 112434528969722038816768052) (lf 130852890460196) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 10134560903) (lf 1121531563521933528) (lf 8707836088069808390212) (lf 10134560903)) (node (lf 59926403964941) (lf 12080144436) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933703852101) (lf 123155906297886) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876131) (lf 76974940848136) (lf 1876131) (lf 1876131))) (node (node (lf 2080497675) (lf 3490077) (lf 2080497675) (lf 2080497675)) (node (lf 93091568025198314593337380) (lf 878296496611885096) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 139650191573046) (lf 5436448841) (lf 5436448841)) (node (lf 132506789388457) (lf 7674728317161321299980) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 47830836371463) (lf 3408207) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953542185) (lf 1144021519950659638) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834406084) (lf 1134993975838081054) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192058031) (lf 118757188632596) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 125905692565637) (lf 3473789) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575583) (lf 1144050657881211000) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 819754093328646196) (lf 680011) (lf 680011)) (node (lf 139104664461493) (lf 8560262118987189125158) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 1597573) (lf 136905775538391) (lf 118760544075846) (lf 1597573)) (node (lf 8486322024707362447522) (lf 878296495001272336) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 565315) (lf 7379454313390888255504) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 8855446060660679245876) (lf 15101305045) (lf 15101305045))) (node (node (lf 92918464454791) (lf 1720444884563509310) (lf 129756331606096) (lf 92918464454791)) (node (lf 61026049810471) (lf 14362001443) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 98967589650476) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 127552476479496) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 3359023) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 1080958479508570156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085524113) (lf 15033172044) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722712141) (lf 127552879132686) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1288081172555022350) (lf 3473755) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1116998273120764072) (lf 1117002671837872200) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 135804250415255) (lf 9298059825442386935848) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990160) (lf 114359276273686) (lf 132507124990160) (lf 132507124990160)))) (node (node (node (lf 1409392645) (lf 9372063017957968363702) (lf 1769560) (lf 1409392645)) (node (lf 10920940896786378424328) (lf 963877532305375248) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 125908377215173) (lf 9297978747454954586128) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114603743) (lf 954868679756578880) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624254603) (lf 3350935) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 16912449571) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7181279307) (lf 11677564974) (lf 7181279307) (lf 7181279307)) (node (lf 7986798663) (lf 114358336749576) (lf 7986798663) (lf 7986798663))) (node (node (lf 936828446616682632) (lf 3473723) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 819754099167117364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916691) (lf 131956428636256) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091621) (lf 6125057704176870785044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15033680016) (lf 3178857) (lf 15033680016) (lf 15033680016)) (node (lf 4362575917) (lf 139651063988300) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769431) (lf 864785691555921964) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867123) (lf 7969822192339821985828) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 7231862348606289805445) (lf 13872496543862660726840) (lf 129754720993336) (lf 7231862348606289805445)) (node (lf 1400875) (lf 11275624488) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 9298275985030361579536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101272273) (lf 1144031961552699468) (lf 15101272273) (lf 15101272273))) (node (node (lf 95117487743115) (lf 3522833) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308920467) (lf 900827138461597726) (lf 16308920467) (lf 16308920467)) (node (lf 7449747531) (lf 136351522422836) (lf 7449747531) (lf 7449747531)) (node (lf 66528037642341) (lf 90169349013516) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136283283) (lf 3162439) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 100066497495094) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 783713201681711134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523751535) (lf 7674674278363839266836) (lf 8523751535) (lf 8523751535))) (node (node (lf 29140078338053) (lf 3211639) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592311) (lf 1144031966183538774) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930389) (lf 6715425586424339398702) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905641320661) (lf 108862791794726) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 11208351879) (lf 1121531562716496056) (lf 129755526299716) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 12214362166) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166948361) (lf 139648580960286) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892515) (lf 7231790284410349322248) (lf 1892515) (lf 1892515))) (node (node (lf 3154239495) (lf 3440927) (lf 3154239495) (lf 3154239495)) (node (lf 101716973740181) (lf 900827139132686376) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 117660629778496) (lf 6510223433) (lf 6510223433)) (node (lf 136905372803241) (lf 7969930265536739541004) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 100615985488019) (lf 3162451) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511308765289750364200) (lf 105558217089088) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9003002017000365523092) (lf 9298275992726942973982) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788374758) (lf 9076536757075279380502) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 8412490009117514285188) (lf 3383707) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325175) (lf 86871082516496) (lf 17114325175) (lf 17114325175)) (node (lf 1810635) (lf 7822284277342989189172) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 107764488110136) (lf 9298276040563618513076) (lf 9298276040563618513076))))) (node (node (node (node (lf 1597575) (lf 140204444672183) (lf 134153707094086) (lf 1597575)) (node (lf 1384489) (lf 878300893047848976) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 6641611572038928285712) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 864791189114060854) (lf 1826911) (lf 1826911))) (node (node (lf 110512261111941) (lf 140204243271870) (lf 129756868477016) (lf 110512261111941)) (node (lf 11142328850567594852390) (lf 15033172003) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668971721) (lf 11543347244) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 1114120) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361882121) (lf 3522863) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 1135001675037114412) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329702032) (lf 17046683724) (lf 123159329702032) (lf 123159329702032)) (node (lf 68727060930661) (lf 1163278) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671546511) (lf 3375457) (lf 10671546511) (lf 10671546511)) (node (lf 516139) (lf 1144024269602144328) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 8855392010868080934952) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 7969741127546529169444) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630683653) (lf 9372058511608756486326) (lf 1933420) (lf 4630683653)) (node (lf 101716168335497) (lf 1080971122617221136) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 8855337954478412857360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587295) (lf 1144019866924712000) (lf 17114587295) (lf 17114587295))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 17046683683) (lf 1466419) (lf 1466419)) (node (lf 59928820162635) (lf 131953073193006) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577798375) (lf 129751499767816) (lf 16577798375) (lf 16577798375))) (node (node (lf 5570224147) (lf 3375425) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 107214463926324) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929188018558074372242) (lf 136355548954736) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135039063399416036) (lf 90169885884436) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1335331) (lf 3195245) (lf 1335331) (lf 1335331)) (node (lf 499765) (lf 1117009266760155220) (lf 499765) (lf 499765)) (node (lf 66526426865737) (lf 9298023798844391161900) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727597867093) (lf 8707745998485074772004) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 2617319431) (lf 136905775554745) (lf 7674737355146901635140) (lf 2617319431)) (node (lf 11745468587) (lf 11543273516) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 95668115193886) (lf 48933166964805) (lf 48933166964805)) (node (lf 827427) (lf 1117024657037197388) (lf 827427) (lf 827427))) (node (node (lf 94567664820362) (lf 3326229) (lf 94567664820362) (lf 94567664820362)) (node (lf 31339638579221) (lf 1080971123556745246) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449698319) (lf 109963377180726) (lf 7449698319) (lf 7449698319)) (node (lf 108807751456828358694338600) (lf 101164465455116) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 116560313360530) (lf 3424585) (lf 116560313360530) (lf 116560313360530)) (node (lf 9076653868811560468630) (lf 963877534855512118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307530389) (lf 9150368773764572102686) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826438324271) (lf 7305793440084505690132) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 88255274414894044026257412) (lf 3449251) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 1135039055815114819) (lf 4228309039) (lf 4228309039)) (node (lf 1117015867454570708) (lf 9371846805035894243374) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 134706483601589) (lf 135251071254566) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13356032135) (lf 1711436585662906428) (lf 8707800060372300988486) (lf 13356032135)) (node (lf 130303739125925) (lf 12885450816) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 100066832859176) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 90169080578056) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387275) (lf 3178789) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322573461) (lf 810742501865848876) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223377) (lf 138551351017536) (lf 6510223377) (lf 6510223377)) (node (lf 9150666052579048063144) (lf 118756651761676) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 118209782210711) (lf 3391829) (lf 118209782210711) (lf 118209782210711)) (node (lf 136901614297269) (lf 1080971125838446656) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426915254355) (lf 8855211866882985787432) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144046262788341934) (lf 101165136543766) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 30239724216359) (lf 3506559) (lf 30239724216359) (lf 30239724216359)) (node (lf 9371810785588483047582) (lf 98965710602256) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122060556353738) (lf 7822320306140008218676) (lf 122060556353738) (lf 122060556353738)) (node (lf 66528440377431) (lf 127555697705016) (lf 66528440377431) (lf 66528440377431)))))) (node (node (node (node (node (lf 286727) (lf 69826975260759) (lf 108864805060676) (lf 286727)) (node (lf 100617059377319) (lf 10939924496) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223028284) (lf 116557896908816) (lf 175926223028284) (lf 175926223028284)) (node (lf 794717) (lf 954862082686812212) (lf 794717) (lf 794717))) (node (node (lf 40134926016521) (lf 139104597409980) (lf 134153707094086) (lf 40134926016521)) (node (lf 1062952877763674276) (lf 622627) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502125765) (lf 117659019165736) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597349) (lf 9076545756577952743432) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911367) (lf 3326245) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 900814494413422636) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192781) (lf 123158724870216) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870386419851398) (lf 3424599) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 136902151184565) (lf 109964249628744) (lf 136902151184565) (lf 136902151184565)) (node (lf 47834326425623) (lf 8264961092519480180776) (lf 47834326425623) (lf 47834326425623)) (node (lf 1657386792662138960) (lf 1228822) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 1597587) (lf 140204310421687) (lf 130855843250256) (lf 1597587)) (node (lf 57728185999399) (lf 900799095143686160) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412161093) (lf 7084360451406527102992) (lf 46734412161093) (lf 46734412161093)) (node (lf 778327) (lf 8855446061760190873654) (lf 778327) (lf 778327))) (node (node (lf 900812293645844612) (lf 3187075) (lf 135255768875116) (lf 900812293645844612)) (node (lf 131403384971431) (lf 16107462768) (lf 131403384971431) (lf 131403384971431)) (node (lf 7969930299079227113608) (lf 136350985551916) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956877) (lf 3408183) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 819750800632234030) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 138552693194836) (lf 5839167571) (lf 5839167571)) (node (lf 59930162339885) (lf 127552879132686) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14966841503) (lf 3514795) (lf 14966841503) (lf 14966841503)) (node (lf 1548459) (lf 131948912148547) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061472918) (lf 7379508371979579588652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662547) (lf 127554355527716) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221568645) (lf 66528440295481) (lf 7969876246530466807864) (lf 13221568645)) (node (lf 128104447385737) (lf 1144003925214478352) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839052807) (lf 1134986279256686608) (lf 5839052807) (lf 5839052807)) (node (lf 1585320401457348688) (lf 8855401035659521736776) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 3020038157) (lf 3293449) (lf 3020038157) (lf 3020038157)) (node (lf 7717937171) (lf 783713201077731358) (lf 7717937171) (lf 7717937171)) (node (lf 44535388872717) (lf 105565196386356) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 7231790286609372577804) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161436819) (lf 3522881) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669463) (lf 1080971125033140276) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135158293) (lf 139654889193596) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135039063399366828) (lf 101165002326036) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1351843) (lf 3457393) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 1008923977362178134) (lf 12953559221) (lf 12953559221)) (node (lf 123709622509781) (lf 1080958476085723180) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727329169461) (lf 8707836070477622345764) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4764917767) (lf 136905641238713) (lf 8560226106682844512324) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 13087653934) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 10603823134) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925349) (lf 9372081013107238862932) (lf 1925349) (lf 1925349))) (node (node (lf 2080514063) (lf 3391773) (lf 2080514063) (lf 2080514063)) (node (lf 64325255864341) (lf 1144001175226966046) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407022094) (lf 131953610063926) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 136904835915945) (lf 1146892) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 30238650327059) (lf 3490125) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558569) (lf 1135007172595253302) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206597) (lf 9150404802561591132190) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735787) (lf 7969930269934786052116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 125906229469349) (lf 3391869) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341855) (lf 1135043458626453624) (lf 8523341855) (lf 8523341855)) (node (lf 761931) (lf 9372026949020989390894) (lf 761931) (lf 761931)) (node (lf 136905641205941) (lf 8707800042780114944038) (lf 136905641205941) (lf 136905641205941))))) (node (node (node (node (lf 1138821) (lf 69826975031351) (lf 134153572876356) (lf 1138821)) (node (lf 100617059360903) (lf 878288798419763216) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559225) (lf 136349106503696) (lf 12953559225) (lf 12953559225)) (node (lf 8389369933) (lf 8855392017465150701620) (lf 8389369933) (lf 8389369933))) (node (node (lf 9740205152082650513412) (lf 2089087) (lf 118761215164496) (lf 9740205152082650513412)) (node (lf 1062952877763625100) (lf 14228414548) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912455614601) (lf 138549740404776) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 108860778528776) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206245908618) (lf 3457321) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 6936804533563976614036) (lf 954857684640227372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750363153) (lf 139651399532616) (lf 53331750363153) (lf 53331750363153)) (node (lf 1071986469458493610) (lf 108861181181966) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1279072875734794252) (lf 3359067) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1116998273120780468) (lf 963880277192015939) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 103367511432038939215151126) (lf 7822320299542938452008) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074449) (lf 7674737329858134196246) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1409359877) (lf 140204310192311) (lf 129756868477016) (lf 1409359877)) (node (lf 57727112224777) (lf 954842291477438480) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 9371756716550672252944) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 8855337980866691924032) (lf 778271) (lf 778271))) (node (node (lf 2885804043) (lf 3293443) (lf 2885804043) (lf 2885804043)) (node (lf 131403384938639) (lf 16644333688) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 100067235512366) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 108860778528776) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697043081) (lf 3211577) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 1135002774548742190) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102158438002440724053245970) (lf 136353804124246) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104396091627) (lf 6789077440436839301140) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15101075615) (lf 3228003) (lf 15101075615) (lf 15101075615)) (node (lf 104466222563498) (lf 138546787221571) (lf 104466222563498) (lf 104466222563498)) (node (lf 48934106603593) (lf 7896026213243641315372) (lf 48934106603593) (lf 48934106603593)) (node (lf 16309182643) (lf 1343524) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11074183301) (lf 66527500640313) (lf 8707800052675719594040) (lf 11074183301)) (node (lf 1044928033423917192) (lf 10940039198) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035945575462789314) (lf 8855446040869469945872) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101321425) (lf 1144030862041055308) (lf 15101321425) (lf 15101321425))) (node (node (lf 5167489029) (lf 3375377) (lf 5167489029) (lf 5167489029)) (node (lf 16308936883) (lf 878301993499017246) (lf 16308936883) (lf 16308936883)) (node (lf 100344237589254090412032012) (lf 117659824472116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841))) (node (node (lf 3556941829) (lf 3260741) (lf 3556941829) (lf 3556941829)) (node (lf 135802505322663) (lf 1144013272338382900) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135043605) (lf 774706002426953758) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574823) (lf 134150351650836) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1351717) (lf 3228021) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 1135024766928781398) (lf 16980091061) (lf 16980091061)) (node (lf 136904298930391) (lf 9298167914032467279916) (lf 136904298930391) (lf 136904298930391)) (node (lf 112434676543674628493180980) (lf 134151425392676) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 11208302727) (lf 1121531563521933496) (lf 9002983993249698086980) (lf 11208302727)) (node (lf 59926403915789) (lf 13087703092) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 131951999451166) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 8707493781512778776584) (lf 1925351) (lf 1925351))) (node (node (lf 3154239499) (lf 3522845) (lf 3154239499) (lf 3154239499)) (node (lf 93091568025198314593337364) (lf 878297596123529256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 109964048269376) (lf 6510223437) (lf 6510223437)) (node (lf 136904835899593) (lf 7969876222341210996748) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 47832447049751) (lf 3457359) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023605) (lf 900825483422728227) (lf 66524816023605) (lf 66524816023605)) (node (lf 8117540287063797563540) (lf 1144001175227039774) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203907735727) (lf 134150351650836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 125906229436549) (lf 3506557) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 1144052854756982908) (lf 17114341567) (lf 17114341567)) (node (lf 1558297154291384394) (lf 9297978767246163886132) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 139104664330421) (lf 118758396592166) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 1138823) (lf 136905775538359) (lf 127556637229126) (lf 1138823)) (node (lf 8486285992611741450374) (lf 783705504496336912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 756683907336044560) (lf 581699) (lf 581699)) (node (lf 16980386013) (lf 9372062981116543303732) (lf 16980386013) (lf 16980386013))) (node (node (lf 110510650499207) (lf 1720444884026638398) (lf 130855843250256) (lf 110510650499207)) (node (lf 61026049810447) (lf 14362632278) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035269) (lf 100067101294636) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 129751499767816) (lf 16443580645) (lf 16443580645))) (node (node (lf 9346855575561) (lf 3408175) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 1116987276527599660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178546321) (lf 16107044940) (lf 132505178546321) (lf 132505178546321)) (node (lf 68726792478797) (lf 130851414065166) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1288081174635470870) (lf 3490139) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 516157) (lf 1135017065582231619) (lf 516157) (lf 516157)) (node (lf 118211661586583) (lf 9371846801737359360040) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124957392) (lf 118757322850326) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 2483134469) (lf 9372063017957968232630) (lf 130857453863016) (lf 2483134469)) (node (lf 101716168335525) (lf 1008913528579162128) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026937276696404162) (lf 7822284257551779889168) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15101321375) (lf 1008911876090331200) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 16912769148) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 876619) (lf 116559910174766) (lf 876619) (lf 876619)) (node (lf 7986798631) (lf 8560262102494514708488) (lf 7986798631) (lf 7986798631))) (node (node (lf 1543675923) (lf 3506491) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 864790095440904244) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309215443) (lf 136354475212896) (lf 16309215443) (lf 16309215443)) (node (lf 132507057823917) (lf 90169885884436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15033958558) (lf 3211625) (lf 15033958558) (lf 15033958558)) (node (lf 532541) (lf 963886881576763476) (lf 532541) (lf 532541)) (node (lf 66526426882121) (lf 7822284272944942678060) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306159669) (lf 9002839860469435924516) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 1105927) (lf 13872496542763149099064) (lf 130854232637496) (lf 1105927)) (node (lf 3154485291) (lf 13087604776) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 9372080975723843518480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764496) (lf 1080987063388209228) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95117487743109) (lf 3178773) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929043885775664726162) (lf 107212987531294) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436399631) (lf 138550545711156) (lf 5436399631) (lf 5436399631)) (node (lf 66528037642313) (lf 91268860657676) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117110136283269) (lf 3211591) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 100060658950198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726246480931749908) (lf 7895990176750040891422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826572574767) (lf 7969822183543728963604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 88253503491431971867082756) (lf 3252619) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 1144037463741677664) (lf 4362592303) (lf 4362592303)) (node (lf 136903762026697) (lf 9150395804158429397038) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905641320629) (lf 114360350015526) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 13355835527) (lf 1121530463204868280) (lf 134153572876356) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 13087719478) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259970569) (lf 94569274638376) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 7305577260705321746440) (lf 1990891) (lf 1990891))) (node (node (lf 3154370575) (lf 3473695) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025331) (lf 107213658619944) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965257) (lf 123158187999296) (lf 7583965257) (lf 7583965257)) (node (lf 132506789159081) (lf 114358605185036) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118208171532435) (lf 3293523) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511308769138242388008) (lf 107215269232704) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9003002018649834291348) (lf 9372062969021915398174) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9372026984762366017710) (lf 90170020102166) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8412526037914533249156) (lf 3408255) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 92368640737296) (lf 12819226783) (lf 12819226783)) (node (lf 1827027) (lf 8265006135112823734324) (lf 1827027) (lf 1827027)) (node (lf 9150688575524852891828) (lf 108863999754296) (lf 9150688575524852891828) (lf 9150688575524852891828))))) (node (node (node (node (lf 1204363) (lf 136905775440087) (lf 1622086) (lf 1204363)) (node (lf 31338833174565) (lf 819744752043212816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 6715398548333900709904) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 8855337975369133785142) (lf 6510338135) (lf 6510338135))) (node (node (lf 110512261177481) (lf 140204243140798) (lf 134154915053656) (lf 110512261177481)) (node (lf 11142328842320922066958) (lf 15033720928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311039013001) (lf 116559775957036) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676933) (lf 101164197019656) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389073414974177288) (lf 3309875) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424767508531) (lf 1135014320024813612) (lf 65424767508531) (lf 65424767508531)) (node (lf 131955422724240) (lf 117661971955796) (lf 131955422724240) (lf 131955422724240)) (node (lf 68727060930637) (lf 107761669537806) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12819095703) (lf 3408225) (lf 12819095703) (lf 12819095703)) (node (lf 417835) (lf 116559171977292) (lf 417835) (lf 417835)) (node (lf 9076798002144061571270) (lf 8855446054063609479208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852679251) (lf 91270471270436) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 4630814725) (lf 2039929) (lf 1949806) (lf 4630814725)) (node (lf 128105521160359) (lf 1116999919636250640) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026937276495052932) (lf 9150485859658302554128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1843297) (lf 8855392024062220468288) (lf 1843297) (lf 1843297))) (node (node (lf 1140957195) (lf 3547567) (lf 1140957195) (lf 1140957195)) (node (lf 3691421747) (lf 17046986878) (lf 3691421747) (lf 3691421747)) (node (lf 59928551710789) (lf 136351119769646) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 134149546344456) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 954862087988478004) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 138554572243056) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167084) (lf 91269397528596) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 303139) (lf 3244397) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 1117009263874179139) (lf 8389107765) (lf 8389107765)) (node (lf 66526963769417) (lf 9371810775139363586092) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727597867061) (lf 107763145932836) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 4764803079) (lf 136905775456473) (lf 7969885260326791331908) (lf 4764803079)) (node (lf 11611234443) (lf 13087637548) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 98966650126366) (lf 57729259987013) (lf 57729259987013)) (node (lf 942183) (lf 1135039055815114828) (lf 942183) (lf 942183))) (node (node (lf 94567463469188) (lf 3162391) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987412517) (lf 1116999920575774750) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449665551) (lf 12214435894) (lf 7449665551) (lf 7449665551)) (node (lf 136905372803303) (lf 107761535320076) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 954862087049461892) (lf 3375437) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 1080963977066709046) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 9297942726354516951070) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523735143) (lf 7674728321559367811092) (lf 8523735143) (lf 8523735143))) (node (node (lf 99517413531813) (lf 3539321) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 1135039060579942512) (lf 4228309023) (lf 4228309023)) (node (lf 1117015867454570696) (lf 963865983540887598) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028069) (lf 1359910) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 7305658333200028598407) (lf 1711436585126035516) (lf 114362497499206) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 13087801408) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485877828) (lf 105564391079976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990819) (lf 7969732104954111623176) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365063) (lf 3195173) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447589) (lf 878300894926897196) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965201) (lf 139650862661696) (lf 7583965201) (lf 7583965201)) (node (lf 8855486620552901755048) (lf 127552744914956) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 819742003734659206) (lf 3424597) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288719529) (lf 1135012670153392192) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426915254343) (lf 7895990182247599030312) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144045712696983726) (lf 114359276273686) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30239724199943) (lf 3539327) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581121) (lf 100065222246416) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 7896107282434980642868) (lf 1810525) (lf 1810525)) (node (lf 69827109511255) (lf 129754720993336) (lf 69827109511255) (lf 69827109511255)))))) (node (node (node (node (node (lf 548871) (lf 65428660084791) (lf 114362363281476) (lf 548871)) (node (lf 96218610196615) (lf 9664225296) (lf 96218610196615) (lf 96218610196615)) (node (lf 175926223028280) (lf 117657408552976) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820749) (lf 963869282075770932) (lf 6241820749) (lf 6241820749))) (node (node (lf 9740061023700435124228) (lf 139104597278908) (lf 8560262142076933308496) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 1335372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147973) (lf 123156577386536) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 91268592222216) (lf 7047258181) (lf 7047258181))) (node (node (lf 6420178585566483398790) (lf 3162407) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996881045) (lf 900827139401121836) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395921) (lf 131954818023496) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906726059) (lf 90169483231246) (lf 15906726059) (lf 15906726059))) (node (node (lf 156136825323532) (lf 3490135) (lf 156136825323532) (lf 156136825323532)) (node (lf 136901614280873) (lf 954873077803057219) (lf 136901614280873) (lf 136901614280873)) (node (lf 65426781003799) (lf 7379562412976084877352) (lf 65426781003799) (lf 65426781003799)) (node (lf 1657386792527921232) (lf 9076626829067826954262) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 7158066364012550996100) (lf 135805995245751) (lf 134154378182736) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 900827137522073616) (lf 57727112241161) (lf 57727112241161)) (node (lf 55531042086981) (lf 7822230214356251344912) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523604055) (lf 9371954895824997842998) (lf 8523604055) (lf 8523604055))) (node (node (lf 900812294115631238) (lf 3195139) (lf 134156391448686) (lf 900812294115631238)) (node (lf 131403384971407) (lf 16107044931) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 138550008840236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9003074085041038983332) (lf 107761266884616) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956873) (lf 3424567) (lf 9731956873) (lf 9731956873)) (node (lf 65424633258007) (lf 900827139535339566) (lf 65424633258007) (lf 65424633258007)) (node (lf 7718215763) (lf 139652204838996) (lf 7718215763) (lf 7718215763)) (node (lf 68726792233005) (lf 130851414065166) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 999903581552427150) (lf 3539297) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564851) (lf 131954482479180) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 810742496027377708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 129753378816036) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10000375941) (lf 66528440164409) (lf 107764488110136) (lf 10000375941)) (node (lf 128105521160329) (lf 1143993478645571600) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821732469624815622) (lf 1143993478645645328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457315920) (lf 9372026963314640552008) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5167521805) (lf 3178765) (lf 5167521805) (lf 5167521805)) (node (lf 92487031301390908245950482) (lf 878297595452440606) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928820162573) (lf 109963242962996) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 7674512144379207122956) (lf 16577781959) (lf 16577781959))) (node (node (lf 945853788350218387) (lf 3547567) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 100617327796375) (lf 1116991674574110772) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327403610181) (lf 6715371534432717832222) (lf 64327403610181) (lf 64327403610181)) (node (lf 1957999) (lf 114359142055956) (lf 1957999) (lf 1957999))) (node (node (lf 1368227) (lf 3482023) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 1117010366271782998) (lf 12953559213) (lf 12953559213)) (node (lf 119311441764553) (lf 1135001672419475500) (lf 119311441764553) (lf 119311441764553)) (node (lf 112434676557187077582389300) (lf 118758262374436) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 4765048839) (lf 136905641107641) (lf 114362363281476) (lf 4765048839)) (node (lf 1417261) (lf 12080021539) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 116558836432926) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990885) (lf 8855446079352376918102) (lf 1990885) (lf 1990885))) (node (node (lf 3154255887) (lf 3440925) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 1144021518340046878) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879004368910) (lf 136351656640566) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 136905372803301) (lf 8707691942095406694412) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 47830836371475) (lf 3539277) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524816023607) (lf 1135014320695902262) (lf 66524816023607) (lf 66524816023607)) (node (lf 134705007206549) (lf 9371765731446508404766) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192090799) (lf 8707800032884510294036) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99517413499013) (lf 3416479) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 1144050655733727352) (lf 12953575607) (lf 12953575607)) (node (lf 778323) (lf 9298276001523035996206) (lf 778323) (lf 778323)) (node (lf 136905641074869) (lf 9002947947960004640806) (lf 136905641074869) (lf 136905641074869))))) (node (node (node (node (lf 1204357) (lf 113038991888536552793096246) (lf 1605700) (lf 1204357)) (node (lf 127005875364007) (lf 774708755769425936) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115624304824) (lf 138548129792016) (lf 106115624304824) (lf 106115624304824)) (node (lf 761933) (lf 8855401024664405458996) (lf 761933) (lf 761933))) (node (node (lf 9740205152083120300038) (lf 1720444884563640414) (lf 9003056057440805912656) (lf 9740205152083120300038)) (node (lf 1433647) (lf 14227767363) (lf 1433647) (lf 1433647)) (node (lf 128107668906183) (lf 139649252048936) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 114358336749576) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206245908614) (lf 3326251) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857885867424759972) (lf 963864889196724268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192721) (lf 14227767372) (lf 62128917192721) (lf 62128917192721)) (node (lf 1941613) (lf 114358739402766) (lf 1941613) (lf 1941613))) (node (node (lf 1302559) (lf 3391835) (lf 1302559) (lf 1302559)) (node (lf 1116994424628740264) (lf 963880284506996808) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 103367511432038939215052822) (lf 7896107275837910876200) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507124990184) (lf 108861718052886) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 2483101701) (lf 135805189939383) (lf 134154915053656) (lf 2483101701)) (node (lf 57728185999369) (lf 954870333050617872) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 7379517363785671557136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523603999) (lf 9298059838636526469184) (lf 8523603999) (lf 8523603999))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 16643981379) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663051) (lf 105564793733166) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 7969930263337716285448) (lf 7986864231) (lf 7986864231))) (node (node (lf 14026940557) (lf 3359035) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 1135002771931029550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150867) (lf 138552827412566) (lf 14430150867) (lf 14430150867)) (node (lf 132507057873069) (lf 9002686729286012026900) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 15101075601) (lf 3309923) (lf 15101075601) (lf 15101075601)) (node (lf 1548349) (lf 138551552344140) (lf 1548349) (lf 1548349)) (node (lf 66526426882133) (lf 9371765739143089799212) (lf 66526426882133) (lf 66526426882133)) (node (lf 1108019665060905138) (lf 7231952429390097743908) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 13221666949) (lf 13872496543863466033208) (lf 114361557975096) (lf 13221666949)) (node (lf 1044936279962468488) (lf 10603749406) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 963880284776317062) (lf 9150666003643397701648) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101305049) (lf 1008923970718318668) (lf 15101305049) (lf 15101305049))) (node (node (lf 5167751181) (lf 3408145) (lf 5167751181) (lf 5167751181)) (node (lf 12282388627) (lf 878307491057238046) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114947084) (lf 123157382692916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642343) (lf 6789140486433576091660) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5704687637) (lf 3293509) (lf 5704687637) (lf 5704687637)) (node (lf 135801968320663) (lf 1144013269854871604) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632900) (lf 9371720695450234617886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211047) (lf 1212436) (lf 7584211047) (lf 7584211047))) (node (node (lf 29140078370853) (lf 3277173) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 1144031964036055126) (lf 16980091053) (lf 16980091053)) (node (lf 136903762043081) (lf 9372026947921477763116) (lf 136903762043081) (lf 136903762043081)) (node (lf 112434676557187076642734132) (lf 101166210285606) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 13355786375) (lf 1121531563521802424) (lf 118760409858116) (lf 13355786375)) (node (lf 11068316684945203691532) (lf 12214255651) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 136350046027806) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 78074452492296) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750407) (lf 3359007) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593222676) (lf 819747502097350696) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965261) (lf 12885524544) (lf 7583965261) (lf 7583965261)) (node (lf 136904835899561) (lf 107761535320076) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10256777031044682629126) (lf 3490127) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524279119913) (lf 900825483422752832) (lf 66524279119913) (lf 66524279119913)) (node (lf 9003002018649834406036) (lf 9371909846634584522782) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773485231) (lf 6125057705276382412822) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6641602578041397330052) (lf 3539325) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 1144052852273938499) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 7379562419573154644020) (lf 1827037) (lf 1827037)) (node (lf 134705544077493) (lf 129753513033766) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1204359) (lf 140204444672231) (lf 129755660517446) (lf 1204359)) (node (lf 8486322021408760414342) (lf 878297594512916496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614467) (lf 9150359758868735950864) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 9372080995515052818484) (lf 16980353237) (lf 16980353237))) (node (node (lf 92918464454789) (lf 14093884494345342271550) (lf 134154378182736) (lf 92918464454789)) (node (lf 61026049777679) (lf 14362001475) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502109321) (lf 105564659515436) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 130851011411976) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898509) (lf 3457327) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 1116987273641484332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132506252353681) (lf 16643981388) (lf 132506252353681) (lf 132506252353681)) (node (lf 68726792478765) (lf 134149948997646) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1288081174635470862) (lf 3539291) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 499755) (lf 1135017070347386952) (lf 499755) (lf 499755)) (node (lf 135804116164759) (lf 963862685006004264) (lf 135804116164759) (lf 135804116164759)) (node (lf 132506990739664) (lf 135249997512726) (lf 132506990739664) (lf 132506990739664)))) (node (node (node (lf 4630618117) (lf 9150697582724241866934) (lf 1900648) (lf 4630618117)) (node (lf 92919941079177) (lf 1080953530431176720) (lf 92919941079177) (lf 92919941079177)) (node (lf 954873085387358340) (lf 9150449830861283524624) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114587351) (lf 1080969471202000960) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 16912449603) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 128656485138570) (lf 117659421818926) (lf 128656485138570) (lf 128656485138570)) (node (lf 6912794663) (lf 118756383326216) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422724115) (lf 3522875) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 900827139937992756) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 138553498501216) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091565) (lf 6789140490831622602772) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 123158188507280) (lf 3309929) (lf 123158188507280) (lf 123158188507280)) (node (lf 8389140541) (lf 1080980469741125716) (lf 8389140541) (lf 8389140541)) (node (lf 53332287332425) (lf 8265006130714777223212) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329415221) (lf 101166076067876) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1006706695) (lf 136905775554793) (lf 134152767569976) (lf 1006706695)) (node (lf 7181033515) (lf 11543085091) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 92369580261406) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 1135030259721961548) (lf 843877) (lf 843877))) (node (node (lf 774698310208405636) (lf 3277077) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 954849988058832926) (lf 1482805) (lf 1482805)) (node (lf 7449747471) (lf 139650057355316) (lf 7449747471) (lf 7449747471)) (node (lf 66528037642281) (lf 6789149493632830849036) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 98966046916740) (lf 3260743) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076626847213796245654) (lf 107214598144054) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400518164) (lf 8264925058224903012382) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584210991) (lf 9076626827968315326484) (lf 7584210991) (lf 7584210991))) (node (node (lf 88255274378863047984037892) (lf 3277175) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 1117024662070427760) (lf 4362592287) (lf 4362592287)) (node (lf 136904298930377) (lf 9371765740242601426990) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664576213) (lf 127554489745446) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 11208417415) (lf 2072701) (lf 7969930297422576746566) (lf 11208417415)) (node (lf 11068532865973856010252) (lf 12885426211) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933703852041) (lf 95668786282536) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925315) (lf 7674512142180183867400) (lf 1925315) (lf 1925315))) (node (node (lf 81604190059559036492267526) (lf 3490079) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 99517816152213) (lf 1135014319756378152) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436416017) (lf 131954281152576) (lf 5436416017) (lf 5436416017)) (node (lf 136904835670185) (lf 8707836057283482812428) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 100615985488007) (lf 3342675) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719541) (lf 963877535526600768) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 9372080983420424912926) (lf 1761367) (lf 1761367)) (node (lf 1080995317913796782) (lf 91269531746326) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 8412526040113556504708) (lf 3441023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 94567664025616) (lf 17114325167) (lf 17114325167)) (node (lf 1827019) (lf 8855301945472603127860) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 114361557975096) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1335435) (lf 136905775440055) (lf 118761215164496) (lf 1335435)) (node (lf 22542605918217) (lf 819734301515366416) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 8855220860888101011472) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 963870381587398710) (lf 794719) (lf 794719))) (node (node (lf 756683911430455428) (lf 140203706269886) (lf 135254426697816) (lf 756683911430455428)) (node (lf 11142328850567594852366) (lf 15033172035) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035209) (lf 117659287601196) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676901) (lf 7305793433487435923464) (lf 15906676901) (lf 15906676901))) (node (node (lf 1225023080250851340) (lf 3391797) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772698647) (lf 1144008874291871788) (lf 31339772698647) (lf 31339772698647)) (node (lf 131956429430928) (lf 123159530176596) (lf 131956429430928) (lf 131956429430928)) (node (lf 68727060930605) (lf 8781587005880947834894) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14966579351) (lf 3440993) (lf 14966579351) (lf 14966579351)) (node (lf 1414164371881738282) (lf 116561319460940) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8191327264458147414166) (lf 9150593959243499175976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986896979) (lf 101166076067876) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 9463472261) (lf 66528440393817) (lf 1998964) (lf 9463472261)) (node (lf 128104447402121) (lf 1134996725959720976) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 9371846788543219826704) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 8855446067257749012544) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 3020005387) (lf 3383707) (lf 3020005387) (lf 3020005387)) (node (lf 3557187603) (lf 17046683715) (lf 3557187603) (lf 3557187603)) (node (lf 42336231399437) (lf 138550143057966) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 5460875833932270125068) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 3440961) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 954870335466537012) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972369477) (lf 139654083887216) (lf 48933972369477) (lf 48933972369477)) (node (lf 1080994218402152620) (lf 6789149498030877360148) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 319523) (lf 3285391) (lf 319523) (lf 319523)) (node (lf 499757) (lf 1135023665269669972) (lf 499757) (lf 499757)) (node (lf 12691900407449987498068) (lf 8855337969871575646252) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528306044981) (lf 108862657576996) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 1543626759) (lf 136905775456441) (lf 8560181070686570725444) (lf 1543626759)) (node (lf 15772000427) (lf 11677319203) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 100066161770526) (lf 40136939708425) (lf 40136939708425)) (node (lf 942187) (lf 1144046255204073548) (lf 942187) (lf 942187))) (node (node (lf 94567664820356) (lf 3211543) (lf 94567664820356) (lf 94567664820356)) (node (lf 64324987412501) (lf 1134993975838007326) (lf 64324987412501) (lf 64324987412501)) (node (lf 12322920488879407054918) (lf 116560447045686) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 132506789404873) (lf 108861046964236) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 954862087049461892) (lf 3391821) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558581) (lf 1116992774085738550) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510599237829) (lf 9371729702649489375262) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438291503) (lf 7969876226739257507860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95119098552453) (lf 3187075) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341879) (lf 1144046255204073539) (lf 8523341879) (lf 8523341879)) (node (lf 1117015867454554312) (lf 1144009971320061998) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104933028053) (lf 101166210285606) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1122313) (lf 14020088509751603462204) (lf 8560262136579375169606) (lf 1122313)) (node (lf 130304812884133) (lf 13423108168) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135164195684672269221896) (lf 109962437656616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8929278100447367282850) (lf 90169080578056) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387271) (lf 3227941) (lf 96216999387271) (lf 96216999387271)) (node (lf 103916265447573) (lf 819749701120606252) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 13422395464) (lf 53331750395977) (lf 53331750395977)) (node (lf 9150634525732254580904) (lf 129751768203276) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 963857191810515078) (lf 3539285) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136902151184567) (lf 1135014321366990912) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106488855) (lf 7379508369780556333096) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974385) (lf 118757322850326) (lf 1974385) (lf 1974385))) (node (node (lf 56628540203047) (lf 1597475) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 105562780467216) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 8855337974269622157364) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511223) (lf 130854232637496) (lf 69827109511223) (lf 69827109511223)))))))
set_option maxRecDepth 524288 in
private def p40032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x466e00c867e8f9b1a3c0ed87cd233324044e7c9bf139d312616483ac9857071c362867e984f312461587bb184d31263de87c1189123f604588fd232f278446149b38ef626ca4a9c9531183277c4604599802e16628cac25b055d464e2a789e912fb276c4be51918cfe1ea42fd518f837a00d434481daa31b1ae437d518b801223ec4ef88a2a3130e7c49d89f3125d461e0de912503b527961ea8400916b279445a899d0c8546161da840293b327a442788b7916e276243cc60310f110b6209842ca307277c4a941d7837a075a8c0c2af0eed23fe6038bfd02da2fca464c8c911fd45fe3bb825b07591e963d285faa2fb1fb4443517b827a05628bcc4b10c02133206fc63b07f2227a06dc0db001a037a8b5d16b0c8545de31b882d113945d61f080f5032d45ce1f6881111390aa61ea82a88faf1fa43eb867ea2e31ff4447516f87821c9c43e516d8c8a45ae2029169934626944a1516587da18cc44e86c107921854444870502b544ae3198fd2a053185c3ef888aa04b183438e89c29fa70fb444f458d8b1a44a44794f0d8c86152c0c441618ea642520adc88711121e8c34d867e8153056c0078160814f02a400580a692db013c21b48a99186229e00488a9114d236638484b688ab01e422a48b9902222742fa87ae915f1914421c8950b2b430c4cd4455883a166c36384548acb0fdc450455d8d2e10d2040c3f31135016e45788d8800b001402c8f8480ab15742b285fa800b016c02e80051fa6001402e80571e1a0154089811b0102016402e80570336210c482820518ae18b40c988f5117225b427084b11901001608d805b000a16547ea4599803a04222cac00500b6015c784811300aa066c084912b003a05fc2cc85950bf6066c08991689e330b441d64f038fce21c2242c2c906a50aa61db840481073c0c4964005800a1b2c08d80810226015c02a8f0f0106401c78c9161090e1214421901f06823fdc810884d069e08144398c8a8107046c02b80051e1e044c42184230236015c0028f0f0d960204041807f00aa0ab41548f1906820d3c1028ff7205231fc8129165091e1e528b2d01f095a211c3788c8aa04b4094644841d08aa16643a988a1191d3c66002811b00ae01548b24f0b827a060a227c3b321750016089805700aa45ac002844f1e15001602b916b0d960204041841d00aa458422a859b000a3c628b5c6cb083a044c02a819b225611542cc85950bf645a632881b2889f120c20e9161089e198c33685990b2a45a42fd84b7001a10e28b4c6510a35459e243830aa2cb044c4828f0ea2ab096c141511d915e274278bc6a500a210e2788c999129d041e0cd817d003a041a781c9e111f9210e0cd810c8d530d7c63c448989160c2e35e9160800f15246804005800e0014000848909163c4478986870d52447442180c90db626d445488fd1296075c2178f050a7a15242a38f031e2e04f4026830b02b924160cd9154916722cc48248db9166236a4c5c9bf131544ae05b810891df44ac4775163883a113a8b0c41d08a1457e36186cb0561453e20e914ea28f451c477515d8e8e0ad28adc4e122b344bc47a51578d3e1cfa8aac109003a05f286ad0d512d9454e3828772a23b210c354911ca2a3086436286c91141453e3658450a29b1b2410b514b838e08628a4c13d02f925a64b4914793e6266a8a2c7ab106d450e12d82b4917f187c30284e1117e25a28a0c41d08a944fe8968644a27b10743658454a277071c365821893ab096c39b828891932754464513993e625a246bc9bf11ad26f64ea89bca26f0f34444513593c2252a899c6cb042d26064f98980a26323944ce512f917225b245fc8bf13361912896d0cf133944ae4f989e2930f26944c35129916e2612893c3c9081d44964a789991205448e1e39100a24324844ed88e6a23f096c878511d800e0004343842d0db6252c4f089b4a2371b5c81a51198f7a0ef443d511793821e0a88ac92113b627a2889c25b0561444633786750ee5443e33186650ee5443645d89eca21702ec387910093e31b0441949c193e227cc4e049c591722712873c3bf21cd442686189e2a20f433c87c51058c561d4c44750f9877643e2881c1c903960eb287fd0ff0805440612d8288a1ff42dc44a50bb8ea642ea483c90713be252287ec3a5056143ee36b8784a1f318443de887aa1b30f4c86c50f781c222e4468811ea1eb24f4472c9e711c943ce86f8400a1e307741e58282923f279c48f50ef883e10842fd50ed8b5e14942a950eb8a4a1632874c2f121c5439e308871f10f9439616490e384b60f2c1d650e18c22062286fd0cf1279437629185faa1b7200c86cc2bd065d435e308887a8ef7277c48347798ef219b43bd410f81ca4322086c10d002a043a4d4c9fd128b100445ec8bd1289246e45e891a914b22944d48660a1ab271c4fc50d393f2245e4e38916922727cc48950d18a5e15ba4e1c78310fa270c867c9e713c9433649d90cb93e623ba864c62d0ea60f9444a90c7832e43164fd88f7934a23da861c9f313e1430605d8288a17f0e8c1a950bd87960a1285dc3d90c56225485cc405216f27c44f9893aa16b0f54859c3b5080a03144a1818b117722ec47550b1818a062c857c11f215b23944f388cea15713e4204c61f0c89101e2048395080d42a630283b50311192631183d70329191e32485e10c8d) (q (ReplayFast.packedGroup 6 0xc2a91bc06f0926028a91ac043013d48ce15692318d8a452a4dbc2ad136d158e1f883548ab7158c2ad51e780ca479a4c8c79b23b2203c4c8894c816309f438380b0a45f0f9c207522d9222243a915c5832453190c913c93313394896164830ca4470b44298522184c619fa2b4c569087902c60588264a43f34ec2d98d2aa43b1f9c2b5521b831e486631e81b4a42f443c8c651bd8d721a4c3c486faa2f30fcc1d651718c7a06ca8b2d11110754546035809ea26b185444150d98d8645024a3c97311c5170e2e18946a17f184c2b650b18b66301a7b9c153028d1a36346842e9e1b08fc03680a2937326e47cf49f391f217b24f3c0ab114d26be03789ae93bf18ec0d349b5863e0c847b946d98db21a1c01d89b5226a10ba4edc5b31a051b6634386d893af42fc20749c990ea1e8c43949c78356333a4dfc69d087126e67d282251f3126de362821491af235c00449b18d96114a4d7c6bd08a526b63028f0c8b4b1b042d2416f80ca05ba02ec46900b91f360de87cc8d5b0efc858408f8d5a023a4d2c3c12379041e0388106920b01c448249a3838e454209ec0770279195e03186568d571054355474587fa1d124ccd1652255265e3139170932b13b48bc41db837a076a0eac1bd03a907660de81d88857104c2154431882610c24c9c35f21b1080e0df8202888f1054223494788e226da47cc94711f123b64a388ec91a7251c4694935934a24d24b7c9a5134525964d2896e927326944b2425992720962458c939116124764cc891c915b26644564963938e258a486c9c7121923464e388d092b7276c4ad492193b62482499c9e7126522ae4f388aa92bf279c4af470393e61c0a4b9c9f312e5248e4f98922932326fc4eb493193be24c2451c9df11451e864e487a08e0726e43814661936219824c7c9af0cc126364d686608bdb265c2f64977932217b24bac9930bd925ce4c685ec926b26542f64933931e17b2296c9770a5924c64b9852c923b25d4296439f926a0e7a487c933073d22ae498839e858f24741634259921e0962004c8ab0011228e4518008915b22b400448b1916200228eec06723b9114620e845091b3107c46c51758c5a45d24b6c41b12d9157620d855c84cb07241324215838e0852109c1c7042512de20f84b683ef07140fb41f5838a07d20f8c1c503e107ce0e281f28423071c1084437883610da21ec41b0879114e20e845285ab072c16a453b884214ea0f7c1c503dd435e1e190d68873106c21c4435883610d28a6c0772299166e363859aa2ef0fcc8bb513b80f644ea78bc41b1e2d48561d583a906a5159e297859c851b159c8bd4287850e0e94146521380de45824dbc03b136d4846037920f8d864582906c69d23e543961f790e491d723ac1cf89a5126904f609e834f0305482e19b83ac9367027c006810a908b18dc2b246db8d821c1433f408f844a211404789b30db545360e3834f229948264538954a40f071c1a186c90425232e0e388ca92f7279c4bd49b788261a1c4db5205a1ea0ffa8f3c41523cd10be209842e840306fc100421980ee071c1a78218a3cf15fc22349858b1617b44c289db1321232e36491e691832304465520384fa0eb289ec07b2279156e2ad85fa8b37107403c859b08a524260318908915f188445749e18b6e348a4ddc9e113754806346854d0f9547fe02080a4a3fb066c0bf492f93e624bc1cf51fb87960c528fcc6930e0a1e2439f51338cea1dda2bac1c7226515c62b885f10ae947de1e382828877106c21d51f5807e04ac04f519d8932467246ec9df11b9196e1a281828caf196c32b831f040147ce20d804b087147c61a2839092970e4c1c883f105e70bfc17983ac811f06fc04745c3929615244f089890b8547be3808728a3db164c0c151eb808e03628f4c1a302114476408867e869b1e9c1d6434986920d341d649ab93c226ac3304217838e085a4a7d11d129d467634b86fe8007000c0b84091803a0372047c6b52339000604780010121479e1a18216a3cb1c143bb51e38f121ae43bb51e191ca23c28efc2630759465e8cb894aa3bb06fc35b82008d671054359857d088d476e33a877ca3b3104c3468547085d1696419876f0cfd168e2d185f50b49453e03d914ea3af14bc2d049b78a9210ba4abc047234905be20a844702de23844ab46ab8d661624223405d8d5601744db808d118b2664462435980d602921abc357074e0d628eac69510ca1bfa8e9c89d0ef94746007800b02f9473e005817ea39b1e8c42d8836889b10742264909837e04d418f820102e22424470c9bf11c1114603a8450862f078c0aa8313862e0e8c18951cb8c420f948e4c893238f43140ca513380f644ca8e2c5ef030b0fcc44e4181830a005c0c051c3903602023a2c36b0e8947061eb862322d546fe1b0836b19b11d16669837119891d063a286650e8146f630680c922de1c9c13989eb1223271c48851bb89fa13c468a46ab8d561b6a8dcc255053d46de1a78345049546d63d187f2867f0cfc19c83aca367318462e835f18bd20e61f78350906b20d43378838a363071c10cc6c9043146be1f49142a35b106c309843c926f27f41cf8947126d46ae19789f7124f276c49351a990061ff467551a7850a0a3412e80d8a34b02bc06c45318a621eba8d1c955139727844e551a1815e04228cfc1c904ba009a8cec3210401) (ReplayFast.packedGroup 6 0x89c7844f059e0a3c2410f8e6ea7971c143618772a793002c8b0442d8d2200f421652578d7e08f492b53c7807a1a440eb519b8036466a4dfc207055d10b6216912503ad125624a89bea78b04948d053c3829e2fea89fd13f10f948064a79200a783056418a53bf8d821dda051c12d007e028a47ec691007a23f40eb53bd8c5e065a9ddc07302214ee61108fc0a76f18441e1887ca76b45d49d9d0cd08054ec649e83fea75f184443e53ad91da27bc43e48d791ae05429d5c8190b39478e8f180e71aa9478e0718cb6a32f1c148f1442ba32e10aa9d4c7d10f5d4e9e3e88886919345a485540d1919203429d2c0130cfd021e4618086800300ac00053a38e0a30aa9d0c13101414e7e20d841d0951254e4a986aaa73b079c141539b8fbe221a9ccd18708594e5e3119362a72b027437a84a6a7270f5c2015391813a09328bec617079a45f29c7c0cf03154a1e2768601019e062c9439378a71b1a7434d856aa5e7180c979538b8c7220840bd85a0a7130f4c1959387880624fe493893ea70b1c242fd538382aa1f9c2b8538182ea05e4013537f8c421814499537d8b46169c29785dea6f7098415a53798c02133a9bbc7330e5a19fa9bac7d90fd619fa9b9c6212526165432153718cde198c3fa536f8c0a4192949c3df25254db630290652262190a9b5c4fb0c3e4da6302906526cf44c432253658c8e047c469c8d3134d4d8e0cb8277a28e190a138c277072e09c2832c3bf018a062a758d0651d62117c83c50719fe63fe42398e889d7311bc2368eb888f3419c753847920e14d8610282b2a6bf0ecc990535d8d4607da25cc5eb097215429adc3f726b3206415bc63711390ace15b83a9056545be30092bb22dd4d5e1028356a6ab1db49a75353a42a0ac288bc4ef222d4d46319934f87ee227a200c401269b42dc449534b8c2a22229a4c9130531084e3648212a68f180c88c534584aa26929a1c3c911114d060398210a67f095439080cf04e54cf63aa933b87ca18bc44a53398dae215299bc6371fa54cd61dc81cf06de0bba999c69f03e5246e14f891b09c54b2e0a492caa663183443e49378ffe0af449b8892a65f03848ae532ba6560a7a0f8c69f03e14cb640d889ca65723dc48c532983f60a62993c39d05d54c96489829ea64717fc2dc863ea5271884949532184aa09ca98fc60d22dd44563e29114a63b1db48e1531b8de60942267c4b1099d4c663f08886a22f0f643a9862b222d4c5e3a38894a62b083441c5313915a263a988c82510564c3e39a872f0cfd4b6631392d8a61b0f6444949e586d6279296dc62b25b54c2e4f7929ca6131b343c75307877a1f1443d52df8c2a0f3c31983f31112227444f873125bd4b961e792e4a60b10fc2ce52fb81aa4bea981c25b07ee0ad2980c62d07ca4b6a97fc36b08014bf63aa8894a5f7034c01352f9895e25ca97bc2c906214bd63179294a5e71004978d0df10f94bbe1e792ed8c2a221a49cc93909954bae25884ca938327043c052e983f20cb288ac3bd222a21ea973c92711e54b9630a92bca5c71b1410952e18eda0fdc158807305694b7e360815aa5bb087c7eb497f91da25fa4eec8bd13b94b6e3a98894a5b31ff444952d785064b5634f81f4a5a71b5c3c352d187861844387887ca59f077418752cd8a5e167a965c7b106214b260fd832ca58f12c427152c582920c4a961c073004d4b062849024a57f245c49452bd8e6e222295dc9ed12de18fa88bd11711294ae68ac84e2a2cb1b048b2490f857a07ec487891705354ade2d98646a18f0f948638892a56b1b1c22652b3a1aa137a958c62b09624a9a957c0bb255b1c3c14452ab8ec622520ccc62d02da11048ad8198a22b445417652a993ea433c88c52a7912a435427152a587560a12951c3a905094a8630487bb10f54a7e3159294a53b1eec86b529ba21221ea94cc97d0a9d15662ac85faa52f2034449529587be4a4e3ff8892a5230af449742dd85ba09d292ed25d09954a3e94384cca51b0ee430380cf029e0632945c1010569246e48d8970a513133c943c96311d1261e4c389fa927324e44f652858d4607c2941c9eb12c6133a940c423099549fe02789bea4fb058c3fc83549dcf08141574e6d819e1c9c7368ed104523b9a93dc07922c549e65fc80f517e526be24989ae810749641718082a4ef00f492c912523b148ce0399232a3fb01c48fe400192062314000808ca4eb0fe431d889ca4e718cc44e527180ea483a346c54d0d1926de03989b6a26719bc899526f875a49b63d382d4a4d7011c0af5269842a439410b434180ee0d0410b526789da34ca424c9830b1500b6424802d00b91a9635280510879499616a866703e9498e3858264a4c319d433287f48003001400051f38d2e12548f9525f899e49764b18974a48308e492044878d2e121a8b3c07b22cd49661719258861701e4185525b8d2210b2228c6bd08a1496634781d889170b241aa408381060dca228c48b08a1495e43486fa890f121c21c495392a6022292ac49d24a704c405352519146231e46380d0a49f018c18f8200a49b1a8c0fa524b85920fbc1aa52498bde1682923c66303e525461e59100916700f4348924705c2254445981d8a48f15242175245808645421bac08306e9490e01f80a0a4831afc34c923f842e08540fa90e503e548f635281f4a4771a940f9523980de))) (q (ReplayFast.packedGroup 6 0x1d8ca805513904254460bd8354aa1f0edc1ec950d880a542e49d9509a186367aa83c60d098e21f2a82c00b0421540e109913b042201dc2d1550181ce0a82a7fc113037153f61f7825b079607741bc8205050a444c3c4824aa9f7438486b9471829251c2a7ccce306ca321aa7bc0851a0953d600991a4a91318ec1fc9488a9e70eac18a54f1876e21eaa77c82d1141524ea498d34a9db0c0c14254eb8e6e4c1aa74cee5022a3c6aa56d4ad1121539e360883aa9cb077414354e38de212aaa70c7710ede51d2a6fc7e503ca0c4a935c0df0eca49aa727c5091c9d5376a4b93d6a9b747849eb54d9a1de056aa6bc3f70ee20ac4364943aa893044ca24548b8176062aa44d48b291250eaa6ac0c7215d4aae1da93d69b3f18ac9554d859b3e4a7c6c254d3810a3a6aa31c76d29a6518c98154d387ea096c3b692e12876232c88954d187ae510a93ed3dd24fa0652a67c6f30f1d53360e59478a997096c1fb876d27aa51bc3649112a9770f64a5d532fa6764cbc9de54c98992410aa63c87d221a496aa62d0cf11ca184492d887d0176530e3878950a9830e9c18654bf84be0eb2a5ec3cb03d21f941875473a196244ca39892ea8bf18bca2f54bb93c627bca5cd3f9128952de49e8404a96b07a43f28312a96713dc22084e08533248c48981fb06ca0a62a58c6f303ba092aa57c2bb125d52b61ce8293065952ae1f08196a953433c43e54a78596438aa52c6110786528c0c45481820a5202a14c0e307c250a2a51d10d21ad4d7e9af94a1922223a214cd2c9073a0a62a4fc1e7234952763d8887a92cb25944a154578e6a515aa3dc1e9050951de03b8214a6930f541548255269224ea8cdc3f305921bc4a3d91c3103651dc8bb87650ed249d41a98355233630ac012817ea9371fc418954999a6a0d9c6715497a1ea1012a4ad0cd0809524e1b88c86a92314949f2548f8e0a0a12a46c10d1e35522e10c89a300e6277aa44d233134601dc0d3548787560e9491054859a5205b4635548387560e9418754818206009a900c2cd0f5d00ee900803aa8ff0c3c188804d03e551f638f8dc2a8f70b343ea88b8908b206442254798596009aa3bc7e510d951d61e590e322060b3433f532ba2ea0f849955325a64a238aa39c299064a06429d6c3c10c224eb4a0c54718f620c52a1ac82b286951be158946b0569488688192210759355e6ab8f1aa8db01cc465546b80e6085aa34d0f5080d519e0ee824ca8cb1bc43ca5463821a0fdc12d90e925c24682a30c2cd0759517e0718196a8bb10cc3f786a6a8b7199c3318836a827504c18a5459875a440c12f867e9aaf039c0728d56a8af07a414353b9813e129a847d15113bd3f9e7f393b9211d5156025843ca8a700740c1545180d2277aa27c1fb1fb9513625684a300de4502a25c1171dc943a612d83cb21d20a0aa24c51f09fa40aaa23c39d0535511605a8264a88703943168196a88349d49df80dea87f0f2c142943d85e20eb2a1dc63b07f22282a1cc7710cfd50de178828aa86b209433f54338e8e1e12a18c0c9285f13c4267542d87a643caa15d0d702921ec42b854298c52065aa13c8e527ad50963b6878e934b0edc98f89a513de0e6ca11c8bd080950861f883aca83f0774961830ca83b05b43148194a8370f2c0ee92c306294cc638e9330a83318448325417a1ce18448869064a82b19fc40f820f06a5504e1d5828a903f205440f867ea8230a7c489893a8ac70b242b1540f83ba0942a06c3cb03d24ffe12d8284a5e71d9c3b5867e83330f740cc50fd87d243f2003c473000d12e62f284b8a50f0edc97945c3877e4a1a238c4710b854bf61f192fca1d71874875537989da4de2863c62f218d4b3e1e592ce93b716f44ed491d88322472498c419126114b620c852c858f070c1634259838209629f1c3bf271d4f7631793fea52f0f7c94b5307879a4f8a92dc3c327b9028e03780a28d5700f492d468d8c124c1a01dc03b0d19019603286aa8ad31a842b4523b80a248ea9a5c3c9269526c603d89b08db70fb47e986db113950261f290cb21865022a05d3010b2a42aaa04c62f27fe06543fc81630b41501e1fb87710412444aa02c6010a0a1912993d32704dd4e3e307938ea807183c20190f5271d483678b920d050550064f788bd05514ffe1f28892a5970f0c30888e5219e062496590d69073081441c52978c4e4a5a0c2c63303094ff61d983fea7f7182c83253f98c5e432c86181950646224a9ebc60f27ad4fde3108642a7eb4fd433f82cd21c54fd6104876b22254fce30e93f18c0a190a9f7c76d01bd16362c68194a7db0d9420348d7815600cc46b50fda1fa103a9f5c6230c8a22bc4cd8747219646bc0708196a7d3190c9f3c595112543ae2d590ea9dcf0fbc77353e58962181c2f653e38fc22212961c3ab0746077414240af85620ad405792c2a54b0f2c952830ea7c30f2c1c381dd254a4b3a9efc3b725414f76308818aa7b7142408f53d98c7a06da9ebc0c703154f561fb876d11354f4e2c18932a7a318b444e889907a21d1c95c8196a23b205c88e526b87f218ec06f889d0ed244724efc3f913bd0c6e1e9825507fe0e7c18d829892af1a6c9d14333824a255a198c33307320cc202ec02f0d120172048c047012249aa051c48d014515a60278568a473126491c53cf8d76217437f53cd80d63c2a789ce6f1e26) (q (ReplayFast.packedGroup 6 0xcaaad1c2b5056201cc8d055a1861a56140f9559f84120acaacec747111d566e4068896ab330b243f287d5282955361f4954cab2f430c93483dd2196430c9de832701c224bc12982b4ab2b13a43c8559382ee05cc0135591a4c601dc157558f87ba510aa54c70f29510c9e1ef862f27ba0c9c0ca5263856a0abc362821682370f3498c4117818a031c6e140b5816a498a08ac1170236045408c8ee0a8a35144050558d930e162aac5c5370bf5544616483f12a21562685b958787661012a89c6f701412e8e1f8951297432e845d18026a4fb18bc1f290cb218649f2996c3f32659561618686a30621560e1f88352ab030f8c07387630c5613c4258891aaa17542c154542185925082a9cc2552a7152a6a5488f0aaff23dc1cf557d84d622aaabdc30f0d3e51faabcc9fb112d55de125825100da452aabad0c327b955cea50827283ff0f6420241fd83fe07f498954ad87b6430c49194ad125d55c62e490d0aadf18e40d3556d8de221d2ab5d0df21ad557e1e2955caa9b0f1420747878daa1e1aa9ec63902f6069aa9cc757265554de1f090cb1226065c14f861b2a7954a63648832aa4b22ec4fd48a991520232a51d4a3283153fe3798796a9ef528413754f584563f5aa76c8ed2abd09c6474891104e1536631d90eea92713c4a3dc0e7023d1b6e36d94fea8eb011c8d353a5900614942c6c6290b194b76aaa803f2a493e969d28fa525ba3a4a9d2d571044e08b47cc52a789e24ac2951c62b254d446e034806d055d42861d582f905093b6693a80df0c761b04a6c4e6fa92633d236dc3cb0db60e0c7374d57881e0fac0d94bd5a546103a36dcbd52a723b6412d83e906ee0f2c089917d2a6653b4ab4873721c6440c87482cd05ea06cc44385ef0db6355c64346db87d254dc36d94f5055d355e08981b307d20ddc1c28d57231a446c36290a0a237044c12d82af020a47d428f93cb094e53dc74d4d578226096c1f48377070a0ac48d7857528f601cc8fa851f094e53dc6ab4ed9990e51d4ab5953917aa0f2c089910303663b6493a80df0d824794a9983cb110a53b4aa687d904be4e9276cd4750ef254e45ea953328ea0e1476c9529223632e2aa6c3cb110a0c0c8d34ed9aa7255aca3a83772ade0bc4aa6827d1db232e2aa6c3cb19720a0c089954d001a002ca9a956caab73a6c7ee821f1f59553608980d9234a00548fa954c85e30f2c178955aaadf2f541e581132a722214a768cb90606097414391a7007e002cab755719cf60884740556f822655b6085954d81ce3c12a3ad53906ee2f541e581130e6e54cc44294ed0fb20c0c0e4825d04be0a1c8d3803f0026002c33f8211022651d435c810b2a9a3c4aa3ac73702265474a3a8792aad7102ca9c5569887a1a940258282a9db0f2ca768884aacf0fa420755658ce219dc3b9547b84b61afca3d946eaa6b0f2c0f39534a8f70f2c8c691bd28f555761f6840eaaa7004c01281589db334e46718d331a261d540fd80c71db154e61e58e6f9cde0fac207511b9a6a34e46998755223554ce1e587eb0e722212a94c6bf0df5547e00a8210a3931fe40b191c8aa3b1cdc3c754c5818e061aa3ac6df0a354a261e193d6a4d31d1c99d51c7878643825ead51d19ea2f541f58e6e9d1f14d440987d5240139661f2862f238e4cea5eacbd52a71355e1c1825b2a512f567378d5717aa3a3c1c1926906ee071c69b811321421b1435f91af28ea1e3c3ca870f09d21844a628e5909620f0c063928927ad53161bb8385298951d6338825b2a3e529ca4050a184b6085ca37801b214251d4a93c705287d53166718d3507860f7c3ff862b298a27d4449526984b6535c872926928d601dc4ef551f8cda198c1e59532a8c7117475450a1801600541e581e92ab136161f2951e97ab0f2c5ea8383081d2f566ab91131a6e044c747838506ee3614850946317a9428612d943f0e1e444c3a38d330786184427e89c29b0b444c6c28aa12a4d36164469111221e338c8c68d8513e234d469987ff0dae42826c2cd8513ea0f0ca6250d385920d425eacbd52a4d355ea8e95532aba33d41c183772682355c0fc9489197234e41f190d2aabb5474aae8cf4a8a301aca2854fb878653eaaaed55306ee0e0caae54c787861844a63556383f63a02ab0c78d0949557e4f7887eaabb321c65c944f19c5556e13d83aca9d353a474d555981b20a0aaabc9e321864a5aaaac03f013d554ea8e8cf51d1f0f2c2074e6f822606ca08dce6f1d82046c78741179cde39ac08b8e8eaaa307ec1b48fceaa9f27d494b554d81ce32e2aa5c14906194c2e1e190e111da4c2aaa4c53b0bf5551e31483e5252e05b48e3554587c25482aa1c3e325b10bde17b83acaa833f7c74382291f39434ea8090d31b3d26ce03489b2aa7f0b2440d8352aa7b1d1c44f553b80d6060aa9cd51d19e954dea6b834128d6277aa9ac03f050554a61e58e9b00da54a404f553383ce1cec142551f84b60abc88980e10e8e547c9de553183d24a92a97d2e30426226aa96c2b5055e1b14a95c06d042d54a68fa939caa4f463c3b3876b28e9549600a80d8aa4723940c351b184a2092c03691b0a46301b491855218eaa517ca8fd0c5267554761fe94fea9c30fdca70551b903649d2a8cd42313dd545e2a39046aa2b189c97e51d1a3a24542a06c3f521c5463e39a940ca317463c01a918aaa03) (ReplayFast.packedGroup 6 0x1e1ab65d3e321ea561a4d4c3d913524b62b64c67b0cd21fd2b08c6172c2109c6067872104e24f8ab63c3a111394c86067872126415b160fd8f7686970d2c0d356c384aa0a6ab60c0770b3d3cd60e78f34accf185c3eb8886a75f0f0c47290cf24b64ebc05d966686571f041764291a196248c497819105220caab5fd10910f95af615e96789beb073c6fa5677875a0cdc1575485a90a338ab29d6532ced5aee1be838305a95ae61c08205242a3b9a1a5c34b0759537e1c394dead6f0fe4a8d935903055aae1a2838c86970d2cb55538787a64e1ab07c00d2c1d5ad6006800b02115ace0fa80170cce0b528c8d0ef23215ac60e58023003205fc1ad56af8e721f744424f4d85c60b847a656ad8c6e4d3ab55c1412d531eac16a56a7857a4b9e1ee92e6ac6718ac0739632ad4b185c44456a383f60da4a23d44725915a8630b856aad3f0b847d6569d93524a5a8d5d2bf05390b660b691aa84df0b64137818cad37089c7ee4937877624dab4cc3c71cad5126a248d32ab370f7cacd545f87c6517ab4bd1592c615a5631c91d6ad270fbcaf84dcb9b3a073c6e55691839e3eb20f8d28503e22212b47c82102fd5a361e48e56ad170af4176568987924e6ab43c2971fb95a161c6900290730b3c41c5683876e21f2b40c4c31c8159fe409881d261d59f6212854eacf70954ac04e2787ba0f94713567984aa0ee445556338ec658c2a3ec3bd10fd4726331869f2aed39a633791da90730e0441c4e5787ce58ca72ac3ef040a0f94317883923920d4a6e6ce551cae37343908e689cab395438e947c9cab39546e556778f4e50e249fc2bd07a6578c49f832ca9b7536ca2153a7879e4e9ab3ad0cd2bc559ce1e783acace30e041a955e9828617ea870d5e921c14e1e1af9386abb702ecaed42ed87760bb4af347518ea21b3c3c240b7816e12dab35c3f9220659ac444526da4da59be00e8017021558ae40c962aacdb206c450566b8e623b62b34c8e911a2524ab33c70f050d4a461ed9290abc30f0caf047ad87da585a29bc7ad0a6e0b52b32d24d11090a861f483c70541598e3ff87c8acc30b441a9565f840a0fbc6c242eb857a0baab2ec20507de444a87fc3d921fd14e629c87aea7130af49c4565bac762252b2cc3f50ce619e43b995aaaa27544c124538986be4e22b2bc3b52175595616983acaca719ec01282d4aca3007400780d8ac9f432c861932eac9b0ec4b13564b876a1012acdc6272b35592638787b110fd53761da94dcac8f10942ab56458dea1e3ab05d0e121ae0524b05564391ca579ab20c3bd266158feaf3910d0d1958f687a95e6ac770f0c4fa89fd128b575c4a25639838a071c12556378512097c3be563587d60e3c207563386fe103a9cdc617273558c625884f109c558be3d8888485db053c176562d8216069ab15c5c923ad54261f19508a95b52b44f156298ffe52b2af9d5f31275589e1ec962586da100ab11c32927b9588649d90c325b124de3ff8936ac3f200c198561d84d624bab03c51f1de94ba637a879693ef092cb03824e926f0f7c1b182bd0c5e4f74863893713ee0384129892725d20abab0dc7a3106558661f496178712103ab0ac7dd110553be1f994ee8f7f0f9c1be840e8f6b1ed43df8660ac270e8c1aa56118fbe220ab07c00b021554f6070922d87e254f2137c2e105b648b413742d987720b629c7c14f1a3d4c8699094a1271d583637b824ea6a70fbc102837d2c1a23dc4fd93dd26761fe43a39352ac1b0df41f2862f0db6065407081632c135824773560b8f6255c24ebc3e71036275ab04c3ab1071575e1e195d6854f0eb405ac2a701690b6647188e9125e244416c560780864d7216cc39d05b209ba8d5c3df101a46ac94b56058296053445856038f6221b21a3c347055d580616783acabff096c88095fd850a57ee02495f98d3207d2afbc2d12beb1f4c29855f3a1961b6aaf8d0cb218649f41d5932e8543096c88589f511e24cba14ec2a107360a72af7c699050d57b647689ef21f1441e88388f09b3f0f8c6cf5387a70e264aaf5d0e11f6e57a617390d6abcf0eec305814f03114456308814f2229579649e95e387a6100a885c3c30c222394867910aa65f0f9499755e1a5124434998541d87ba5072aefc9e32231442e92d910b10f9577620187b12ad5576e1298288a553184495492f4abb323940c4523d80a248f2174c8e712420ba2aebc8e5219e438417290d6a5cf05b4314832f25ce0652aeac1cf1f6d4486129892e85db448417647e38fc619faa76c611078653b492d524d85120a14024924caaeb007c00880d88f9f0124023830c8f9355d449d46598f9e19643e452db87b24b6aa1cc76f2871574e861930caba305dc4ef55cf876609caae6c00b02b1572e1e6957b111556868bd95a0ab930c44026830eab8f01041245059906a4162ae2c0210026035aae1d59711c54fe61ef93f911c5570631783e503294ef61e687ed0c2e222a36dc3e52779045e36d811301b6045aadfd5a100860c32aded0f527f95266a4c8cf4a9f353e467a55bb8bea069a72ac7271ca94576129915ca58b1ec496255b9876e42eaadbc74701c20acaadac6750cda20da08bc1171dc956ce0628ee4a62b05dc98a55b183da0c4aad7d34f113618dcad6c6c9106d56ae0e481c7056156a6106931500e20acaad3cffd1f3e09b476d55a5a5ce)))) (q (q (ReplayFast.packedGroup 6 0x5dbc2359680ae9b5d34753576f8c0619144ce976d91ca471abb5c623035231b2626ce91189a3482bb3d7671cfe087474e5767aa823a9c4d8845b1d5931362b881492ece341c6058d2b0b6231340d68c6d0c220f0c0c488e321965074672881b1a7e5da61f29442aecf14bc2b58613189a14842868d07181602147595765ae961bbc34b86e70d321bb442f885710ba34842b88041014a005c020975f02ad5d8e2fc85f30ad55d86309856b187717d432a450d8a1a30ec27f8c408a1b14342838e40ae835d048514c4da8923132bafc3c52e0e103abaecd15019e328abadcd211a6616dc683575984523e9ababc14f1e695d4e01e821d2ea63fc448185472eab3c44218575383b608741718ff0aea33efc7f1821d20915d3e1ef93e78c424f9a8c3c03d0a8e0b8c8c3574d9f7a08a4823574b8d261a6442f8fef0e3e1c745ea8c9aae933f0483390972e9200f42a39187a30e10c261cc50b0a1e30e2ba4cfc1212e0b8c8274fef8d2640ea7e4d0531f9208747f75747904215d2ba2c85d2065573600b95ccae730f1caae437590ae217c34c86e70d261a5c37783752e712f561e38bd4ae870ea42075125a24a10c21bacc8919021c741fe883d2146414c7e4907305c600f41ba9258ae83426c2a39072ae7f16dc8375199a3321962b9ec1872e7744c432057398dde215c349973719193efe7df845b1f795cde1e48884a1a3184c2e290d0a8270f2c0ee9412a86f0f2c1d59436a3c3471c8f08194abe757cc20357358c420edc1ec8645133626744d390c3219e22f4986887b08061fe43d8835d10e15cce1db93f727d226744d390cf117a5cc6a788841080527664ec94f0ae5f0edc38f92f12b0d5c2e3f0970aae5b1e0cb95c9c513415bbe1b696eeae535b3c4a1572787ee226ab92c3fd2dc15c8e6cf85950c8d5bbeb7792b6ae430f9496c562587625892b57c0f5257156ae30e85b30c8554fe2e681b2a00b0eec0c449d387c64fa221bc43708ea11a4802480f93a6203a73ece7d15e553161bd953ea963183ca62519b86f6466a116c38729610176116805c9b770ed46dd4919879e5aba29cc2d30a710c6e48c831aa7d70f949f5490f87b6243a057d5ab015d4c9e1dc9326932320fc4c8513f8c0644fab8ccdd72a630ed4b8c4eb58d2a54c2751c3e3158d210e31088430c85375e1ec83d507a6375a6b1cc830b6e31fa236cfa31ac63a8c2368eb493c316f44f0571f87a20eb2a91d52313395c76a5d931e9b770efc6dd4bb5976a2e3c2d58b88ae37005400580dc976b16c42db8bb4ae3348140c54d6f8c42188c30e8d6eae2f1a8421e5715a21a4c7ab89c8e524b602ec1e5828907564b2a860d2cb24b60eac860518587ae4612a55c0e3295537469448dd0ae2326743224fd79fae1912b87c3e5115d40566a185bd1a19305660a8c00a01345342ce4437a012117c80a404f809e10da749cfa31d253aae1da916c9d273a8c7558eb49d1b3a4c745845d1d195bc6b788572ae1b17e42f9856eae170f3444556ddadba27ea9f3d3e70c895c26310930cae0f0e9c1d0830eae0318841ec916caddf45a4203413f827e056282ec1c520b9527e1e58285293e0a22b76c5d5095553261ec88ae9b770f0c6dd53cfa276093a7b9c6ff279e1af49be4c47adda300261fc5331ee530f616694c8985f30bcb779701188d30be61e8c3f26e630bab82c73727795c0e30286ac86670ccc186507f884219ec33888330b3941a61da818a9f473e8c834845f20fd41760e482849d5711747554fa388d211d482e4e919ff23a441148fa283ff0edc0ff4c47988e13fc61f56d582c6168a60ac5b1180d304e60a96d5182525b678b843512da1a84189570189fe30c69b98c30adff141c2868cfeadfb1a5434c830eaddf5bbc61e56fba19a561ab7cccf10b5633cab7bc3d92a31014669285ab1a5d013e028804ea1430f2c85056f58c0217fc5cf5403877e500a9f4c62127d1552616582cd2a915bce10c859ca0ef071483b56f19e2e0c4ab77c4ff18855bb62de8c0cadd710e4008867e8f9f1f3c06e56e985920fcc1a84f7385963dcab73c66b0cf21d0a13bc62304ee064ab72c3d708095b8e3f7830ea9931f6c29854598c0618046225455a71a1d0a858c7db28fd15868588c0c8ab315842ac543d87960c428bcc3cb28b1421ea64904ca0ef071c1244feb91ca4f8a6b1d077210e11a47574d4b8d3a10d26a4c69d28a9351e6a48d631a960d9c6a34fd7a28e06527e1c62304ee06527cdcfd70b6616e468e42fd85fa50f2741c2c922f1305628684ff182939f67e18e7d044208b47414e7d9cfa089c7cd4fc39f863ad410f8fea809f0f2c025804f28253f5e69685ab1a453a061d583a5062908961128fcf1fae08bc7404225adc63a4c1128e88adc7089c1118ffaa9e71a6434a8047a34e0a1c142804729e55b8631e81b8adbf180c3008d6aa8f3440ca3c83acadbb25bc32256dba1be101ab6ccc6f0b72319aa8cc3b72a3253c2b6bd3df076e43ca6b4c62307ae35963229147032d358e1b883651ac935266a48d6906d2358ab6ac5071b154b261ed92c89c97180c30085ff1c955b4e65285b3193d4d8e31183d726c55b46042956293b7276c69685b11a115b3e4b78646a8a70054a2956cd8cf619c441b532fa186432c12d83ef265d1f8eaf391e128390a461f082908fa71f4c3f147878a02) (q (ReplayFast.packedGroup 6 0x11ac22d974906ea2084a9597512ea63e742cd806f01461144907850b1da63c1c7ba80631f9600dc18f82970d6210c4483820286eb116c34089af1b12461c842406d81221bbc34b86930d32217c35d90731f92116c0368217210620844d74271989a02420e8c1d104e20dd467d41d184e2074465380910dde1a5c349869910be21741438659085a41c47f98ff90146116c7fa442d8d26215c34c885f254a074413880910d2e1a0442e883d06d60d946f688211c223eb481f900f206608a42a3845b03b616c474d842d12011966807903308d640aa0edc03d03b510b64c589cf0b7e19642bb89af2109074634c842d1f5a024420086ef0d2e1a4c34c86ed0d02217c42b885d107a0744816900b1ffa5d6422d821d1d2a405c7ec9747135d07460e881cf0e4209b44a7874d129a403c2359032929b409c4a69006929f41c41148e8b1d322536218894f0cb11d365b684310e9a253481789cf0cb12db67f98edd043a04b401f8f0d1fa11d3622d8431129a273c32c901b01463b8a244c06f0911142e7de8fcd0a8e3f1a216c69710ae2174819903f0a8e403a138c09108020dd434b86930dce1a64376885f10ae217498396111232220c30a8271085a142c3a68b6d06d62dba5b6ce09084a1c84805474d8b6e40ca285c50b1c0a1c8481d450b86d65752216c42d171636a2216c42d1b86369c2db836b20a110b6212842d06d65cfc6d5442d884a140428c904284e309c46d18db51b6e36cc2db842520da41141718fb884e310b46f98e33039e09c2216c42d0e4237c471a81cf0a1614647e0442d885a10946f88e35039e16dc7e2442da0d63eec2db8df4812310041ba86ef0d261a64376842d0e9a38bc6c393072c2224646f78e2b1b6238a40a781cf019e1c8479c80911da11d3621684010dde1a5c34986ed10ae21743a68d932c2224646c68d7916da362a3a6c85d10ae217c37686930d2e10042168b8b0e992dbe0e78fb51f5e151c7d9474d8e9a3804b0889191bf636946fc8b6d8e425d023a6d3071a1510b620083750dde1a5c34986e70d321bb4340885f10ae1aec63f8b6d0e9a10b46bf8d9d06ca37a2216c74d0d76215c42f86ed0d321b9c34986970dde0dd42008c7f16da2dbc6c1835f208e414c7db871d0e3e10b25b7c4010d76215c42f86ed0d321b9c34986970dde0dd463f8b8b16d91d3620086bb10ae217c37686990dce1a4c34b86ef06ea31fc5b687f91042206c5b7874d1b2a2e2e1b590028e9b1fe442b885f0d021bb434c86930d2e1bbc20086bb0dce0dd463f8b6d1042206c5b783b707b236e46c78b8b171a0dac97f904720ae414c7db893b0f6e1c7438890c30d5622444a4874d114936e635d885710be1bb434c86e70d261a5c3778375080231fc5b687f913612dbe70189b11bf92db66f78db9103619943408b6d1c62443c3a98fcb05c6429a5b6ce3116de2db4823905720a63edc3db871d0e221aac4a488a50e9a1dcc82a4db99b0e37bc70c836120a61c747144c7f99da0b5c34087f91b3a31fc66d882110360b246818d0d297a0f643138c9911261c7c4fa90cf276d31fe1b28c7e9b3b411c8298fb70e3a1c7c01e93989b37525c8544d7b9af64142683c5ab27e526c61ec8627269a07fa200c6e70dda341c42e885710be1bb434c86e70d2e1bbc4d8906f1b3610046ce8d2b0b6234840538d3302625d826cec5ad1a55100637386ef06ea1004644882119ee0d946724d9bae9a32226c0d0810b3615d47ca831f1fd926c637786e72e8a116c64486e706ea100467b836519ca215c42f86ed0d32360441082c9061e26c480e4d9986ca3222200cc4d10ae217c34b885d0dda1b9c1ba90511c5a10047218d7baa2e415a626c85f0dda1a5c42e8d7a8803217434b8d812706215c42f86990d261bb437386ef06ea31347f79051208e0edc18981491b321004af190f5238d10062008e1d104239126ccc45b08e6412474e806f014910062008d3f10363392200c7f907b2189c2004d818dce334437686e71b02341a6c8c6212dba4c326c0c6e706ea33dc42e885f0dda1a5c6c0836b1af7414435d8d7b208d362634b86991f8e3ef47df8473135e39fa6c0c6ef0dce32226bdc45b08e63a749099048989b4c1cb088919110a220c30a8c4d1c7e38dc6fb8db91c5a362471e8425039e16dc7dc4c4d989a36446ff8e431b7e39041b5814f039e033c79b80911d9d31366268d811b3635ec6cc8d9d0b6e053c06784251ebe02447764c4d989a0dac7098e0d1c165cfa626cc4d07a637146e4904b1b9616dc7064dc99f6a3ebc2a38dc9280639226e2d0451f66382c0e78dc9084a3712705ce0d084a382a626cc4d20a1372e6e58e12989b313471085b71c49313641089b1189a412c70785b11c25412e0e78dcb0b6e37224d8c3a10746166c4d883509fdf1b9c69e4fb18c2615aa626cfaf08b63ec25eacfe308b63f821bac85f0d321b9c1ba88570d2631345ea4dcd829215c25eacbd51b993abe7e08eaf0452412a5eacbd52e6e329c7f7973704e234627f7d737039e5d7c66a4dcdae6e34f2626c6e70dda2174ba58c4d0a7a37340d7975b2065373642e885710be1bb434c86970dde0dd462680a71d225d342a38ebd1f9a08a482b4c4d9fde5d2c1ba86970d261b9c34c86ed10be215c42e9765189a34845ea97372d0206bc6e656818ae20524748976b2e9a) (ReplayFast.packedGroup 6 0x36a643b86690cf614f43f88ab108361eec83a4da58c3e190a51eca3d1b0336045454a3d9b3a13a420e841b094a128c6ca86f1147a418409384d51e39368e1ec8402947b19ec43b86691a121fc420d8da51b4628f451587bb1b0241d26d1cd091b4a004c01080d90cf621dc33487f10836368c5d487bb201a2e348174da38836368a6d2c0130042036420d8a2f173e368e0638d811ddd36766c58aa09b2b2aa42778a8a9b272ac42d98a989b1f2a442dc8ab09b1b0f0c47290cf2a0e496a6c5c4ed1515362627684f9174d361e2768ba89b072394867942b238d360626284c3298d35fe47290cf238e153486b4d09883610843098d090ada35e63d881492949342620d84211f6131fe3278c4d8c6643ba5eac70f0176531a5c6c5470a9252925c5c64d21dd2dbe5cb8b892c7e2cda5b6c8650fe52d8e81885891efd2d6e098901e86770cec90549cf8e0a1c1c15a49ad8cc619b439f465f8cbe1f2a4a9c6ff2ac2463202cc05912a510de21b8e8c845740841158ff6885f00f4217498b8c2a195a4a7c81d0b3925361e190f3276d24b61bd8f029257019c3cd86b323461f2a483c5071cb524062e386a489b313644b948dd9b2636343e28d7e811f019c04747c78eae1d8c723474d9a1633fc3938c988ddf180cb9a46b18c82045a34cc69f0f2d1a5e6848cdb06ce33b2340cddb0ea6376232ccb6b16b61ff45b146578792221a2dfc51701b63b922cdc96711da4f8a285c3852acd1226282871d227d11de35c86c50499118642b91b485230f5c1d882bd07fe0a4449d44518c5e0f8c8ba876311ee55e21a3c3ab068d10c61ec86032e6510b63aa88ae88030f5c311916c86eb03d4a9c437387821c7c89f42718c46180c6b2423f878e442a101c3cd0c2a4c62051c93d1286024647290cf12de26b486b408386ce578a036c3ed113901ae9db86250962541c060871509c6137c03084432625018e1e590e3297e1dda001c07b10be215c42e883d08ae028c10d86f300d6000c031806d048a08fc7f48fe11fe23fb47ce854717aa00f492c89af120215dc4c585bf0c7a04c4290406d90ba01ac036806f880210c4756406d88ae01ac031885d201e11448a78e8680c701ac807885d00d6115c031859b0a15018e42e80a3206611cc0368063048a3a6a036c83d10ba215c03d80a300d6217c001903308b611cc842909709123af2031c83d10ba01ec051806b2066116c10d854700c60dd47c782e300d9018e41e885d00f6028c819854708e6086c03182e300da3e12031c4570d76484c73f40038436115c274842d006e091411f89af0b3615dc048903308d641d47de806f1f1624ac18f806311ba000c04140919fc211ac7f6406b81462174035809104e2080c7f6427184e211841b9865d047e3f8a1b9d23908ee459c74342719fd2080e11f91670cb90246035902b10ba40cc42e806b0122197423082028123217442b806b04e2024422b83731e2e3f1a1b9c85d10ae01ac138809108ae0dcc23b8f171f810dce91c885d10ae01ac138809108ae3c5c73f406d863e0dcc495806d0ef6195a138d09d212e11dc91c8ebc812301ec42e806b08ae166c138831f0146086c017883d05c61a3c048843b0a7a0dcc036c92d1256272c3bd806c84e33e4c7ca8477247239e2048c029010501ae22b809100d6115c35d93c880d747cc77280a310ba09c47ee86590146091403580351f5901ae22b8659008a028c42b807b04361a0481f883d01060c7c7c2806b27411a0605182451f59196674d885d0d0109c611f8696814721740518659008a002c22b82710d2f3a6c340d01d08ce40ca32ec65d0d024204231908c8d03119c23b907c8cbb3adc75984611d5900de01b907d20c211ac84046598146115c42e800b04e2142e819901d08b6403a138c6bb22c1028e42e827101463a6c807845188e640ca218d06108e64202216c42d1d4e3adc2358eb2885b10b423b847320cd10b6837846f211910062008eb708be41ba200c45b08ce3a9a138c85d014609c401b845724a500de01b906f08b2423201bc43f08c200da1bacfbf1f8d09c680e86bb08ae484a101d2392039074610e8fdc8147115c048c02f087101ee42f9002806f419c22d907c805f5d1404886970d2600bc01b907308b6420a01bc02f2e8a00dc04884010d2e1a64340885f10ae20f47df900f08b600f4824908524b201ec2a389030e3a5d52037d04720ea3ef47c58fe1063e0b8c1b9406d8f961974927402f8d7600bc3769212805f1a5c42e802f20de21740178eb710ba217c3768091005e414401b86ef0d32215c018845f107a3f1c84e808306323602017c0370122100437786970d261a64376868110be215c41e806d005e01bc75e8e7f1d3a01ee01e854705c6466492c406f90ae217c34086ed0d321a5c3778401012200dc349806d1d4e00be23384731f7a41d4823883d005e0b8c0ec808311f6240418c877b139e1f1c32e90610b3615d47f0924f1f1501b60368ebb08e641ca036c83d00da119c239904720c241d47de859b005e3e2c0418319063e15d47f0406d8e3e1c7473f8ebd1d4e151c9e3803d224900de04886ef0d2e1a64376885f0d76217413880372e9a3a44239845b2ece39fc410821d2a823ab403d8216806f21748198697201e0744200806d0e3e1c7413880910dde1a5c34c86ed0d02217c42b86bb10ba))) (q (ReplayFast.packedGroup 6 0x33c52e4a33970a033c5834a278a1e28aa50dc0e10325284e1f18842910328f455c46b1947a2f0a327c3d927d11656b18913911c5150639385c2897f13ec51d44bd933a433c346447b87e65312146c5070c89057e30b8a9108f62ee4009802101b2185c2fe802508363bb41468ef90a9a3b240af95230bfa058425f428d851a106c009802101b23bb430b85fd02c25b244408ef7097a25cc4cd84bf8d62190451a428d8836004c01080d91dda17f40b085250a8615047648ef9051a5cf45e2428d802617bc20e8421051a167a23dc0130042036430b8a7d004a106c25f85951dda150c2a08ec908f63be22cac5250026008406c80c7019e28cc5098dab0b2a13242a0909b110242722cac037144e0f2433b86710836418c3278a3b0de21cdca8e91010ef912fe30b80250026106c2ca80c7019e284c25f90630c9e28eca75815f1436053c7af464f82c21dfc28f44bf818e17f425f864e95a70e14207464f82c228d491386408b2b004c01080d91df508c62ca863e82c308c40b081af14f905860b08dbf1bf508c66fd81610a2208c45b380370c9e2ae2123c3d7280508c61fe8dfb083605846fe86f50de219a433d824715a60f6411886150c261fc451e8be515ee2f0c5d783711af6500c1c88b1d21ca0e4a118c1611bf60f646fe86f50de210742108a3d076a08c45f28af70c560dc4201893b21864c3496c87f91bf22f32118c1611bf614441ec841d083612946fe86f50de21b34338801b25ca195459491f917162e4415981f9042e0fbc15a83ab074a221cb6495532b7e0d741188aeb28062bd2118c3b507b201fcadf835d0806250448682309723049c6ed4b8b804a004c6fb4b2982c237ec6fe86f10cd20094009867b1112220c1e687f502ae37b2569ca3d17e24b945698b2315ce0f5cb658bb2848f37ec0b085111bfa1bd437886770ce2091c30a8ad30caa1df430d8631076a2b0400d802102222ca456e8b2b0ec603d47934b2987b22ca44fe88bd08060dc452a4b29a5b222543b18b28848f05846fe8dfb0dea1bc420e8421147a0ed45f88be515ee0f641b88403135224ec5e686310b3e502483f817b15c1058620f842102c218541238b8b1b72080c2fd861b0c622a645488a6d0a4a579c47693e515152e2e6fe86710cd2107420d86f90df6144c04e84a495a7185420f84211bd1091e5c586770ce205845b387730c2a00dc32a86351bb6091c5c88b9b170a289c569875309de37fa6fbcded22fa055a123c0130042036420e841b094a058430a86550c6a37f433b8669003637dc39f83cf013e06c412382452e860a0a6fbc1610c2a195431a934b03612d9e30a8a438c6619520b0cb8b02c218cc01b86551bee290c0d581610c6638046fe86710cd21074012841b094a027437d932d1b5654ec7018baf15c22d9c5e684ef02da3df2701c0370c9d290e70180370c9e290a701c01302c2008408980371c022e2c319865501b2184c012841b0c9e2ebc5e184fd018e3bac779854902b23b1a0b0ce01006e2e2c33b86710ee6193c5d78bf109de0582700c0370c9e2f726ffc0e51e3d37f620d841d1bf62e2c2514dfb806e2a0a6fcc6310b3937de30a8df5947a2e5a6f9c7f710e92d8e5b190129be3405c7d0826d1dbd37be51e8b7e9b6f0fa48ca40379b6e00da6f6c41b084242fa01bc41b083a00da6f4c6350bf5376e00d802123d136de6db81310026115c00d80a11b6d376609790f09b975b3c4f64dc9804a004c0ab447b8fc2057a233cfa308ce11ec239905e9b8b18dc2fd445b88b611947524db98fbe36e26e1c66900261e743d683c503ed36e620d84212d412cfe2a682e7167d36de20d841d00dd36ae31b8db89b0728ec521871f1425313631183dd1fad28f651e806b0ca3192c20e841f0836108401b86510c9a17ea035ca3d083a106c0358c4d0b5200da626ca3d1b56313422c841d203931366d58c4d154135fe23a9462989b191c4ce8db715152e36235845b1d5127fe00d8013274101ae0358aa092635c549f1479d878e1eb2035c06b147a115c28d47619b664a220e1c99d0c8d01ae274806b0c222a2c30f8db72e2101ae0978b8d09d228f41e186110822106c4ff8a911516187c25886451272266c4ce870f0e461c9c38a913912e623948678d8314ba471c92d90d7006604e43ce81c314da05444a888d514ca2294498876100d5070e20e841b22322ac42e48a99088241820e0c1c1038622aa5cfc1b90a170f142854b8d8c2213a451e8aa10b6e191c4ce88e5238e433c86b85451336187c4b984b1151524e63088939276d28f66da864f154128be2a189728c9f28bc325c64b0c9e43ba517ca3d150628bc289908d1a1236ac5c68a90945f2a0c6848dab147a004c01080d9173e31345c68a2e989b19448464b9f8026008406c8dab173e35fc5c688f11df62ee451590ef189a18d45d9976915a92ee60638a08973f004c0108a8301b2342451e8a2f973e28bc5dc80c70a223bd25dcca2f2bc22ee26dfc41d0036004c20d8511094a128c37a809e9a132a0c6df85d11a1136fe6da8aa09b73107421093aa9b6b2a2c6d58db5133a36de47290cf24b613249db4db5947a18442044db3818e4a3a6d8c41d08364e526d5c41b201d36a62dc8a90971719445c54d818292471a51eca831b0228f46c58da90bae2a826d4cda9152228f46c585d11541) (q (ReplayFast.packedGroup 6 0x26742308da91b4911866c38408868b06f41da85fd03162a2c05d80cf156206f41da86170c7a106c6d484ed0c8e42345d789a70bb6424c45e91770e6e020c580422b950618f401b8b910bbd06f631e8345037a14541158461150600dc2ef85dd0c2e27fe31b90ee88c30d140de822b0a2a18f423086370bba37ea230c9ff031e118453e86050456362c31e8fd326aa43bc3a38ac90c3127fe1a28a7d119706a4528446194fa0d140d484611c5a29f41158e2b15e911863388a7d04560d147158e410eda006c1e2955d070608540d4802502fa06f43c5878d0262145431e917d2e6e177c71f83031c6108ae53e8345037a1454115867100360fb44ff8e3508c200dc57581291196085452a82250f1a217444d4aeb804a004c20d8421070a219c4308157167511861a281bd06fb1454541422b868a06f428a863d04560df401b8e0d0bb110461fc935886fb145433b866900262dc45c289ff2aba38d41e383c9078a04bc57981f7160e1d0c7368b9684570d140de85150c7a37ec43085d924ea382a0dec3451b1629f41f6846106fa4d640de83c92d1a55741c28aeb10ce218457e8886837b29f41f6837d26b20d142308d8b0c7a19dc3388669083a009400d80130cf6106c010822b06fe0e141c4818305aa1fdc10b81f51f822bac43088690bb249d49ea84a714aa04447f3840d23ea0eb41328267037a554c20e84111e1e3df48088f471dc24084030813515160b9c060918a95d738845da901e845729f41f6837d26b20d142308d8b0c7a19a4012801b002655741e383c5035207dc0bf8fc11c5e2bac52a822b0de217640528bb51d5d0df653e837d2aba2b861e4888086fb29f41a284612aa6362c0d48ae114a20df457ace410e8e1db4714437d9c565b241be4ae1868a29f40d484610c7a176c31b8fd326aa1d1c7148a5086fb19a4009841b1c5645dc1be81f51b263f048318f65167e422a230ca7d15c21184576c3c5070a5572230ca7d068a2b840d4802500360fb49ac817f1c5e2bacb448d8b0cd2004c33d841b0842055c16a81f514aa2bb457a955d078e1184431885d167715cc57ec5ef00d9118620d84610ae12bd6334867b08362db4434857095db3f0400d81a9004a0fb49ac817f1c5e2bac20e8013083600843ca87970eda0444115840d075a02c409980a50baa128a575c6710de6370c1c487950eda55da230c6770cd2106c210856d0bde1d0c44e84610f2d2b8653e83450c3e362c31e8669004a004c20d842115c22bb40ab85730ada38142d481f71f821814320899d21de239431b85dd1af62bf45b78aeb27c62bd257ecb3b27c62bf25b7c1cf14b92bb68be888095c329f41f683450352187c6c5863d0cd21074012801b002600842f785fd0c2e3f4c9aa889d0e8e044456483c51c5655740be96cd07064b342e38f730b5202943cb864102661c3c4ce80bb12be38a49bc8ad49593187c3348025002619ec20d81570fe615c42d48641133a433c7148add15c243e456449539336432ca0e434594122dbc1a2895315da2942593c3e114c92bb600d80210212232c00980e5013e295453286710036232c10a866900263c1478481f503f638ac53a48cb87da1db49ea8dfd0566232c1d2955c92a74f641a2ca0916de29f431d86710cd21074012801b0026106c0108fd327de49d4085821513be4544b5b8aed078e55741a2803712a612a45798b2701ce3c4a576c0210036042c334801303e6571452e8671003608545768fa50f1a0452576caed018a039c7604b6f96de29f2684c63d036e009400d80210c764fbc1fc96b72c592dbe31e86690036004c0108dc9078e0f140fb8ddb1c6e042c6848b6f2a3606ca684c6f5036649d48db89de96df37241e283c91c8600dc5b78d09172d390e31e8ddb22ee177271bc37d0eda081487e4ddb9b920f140098669078e07dc1d283ed0ce238dc1c486f32aee4d543b68ddb056938de00d86711c821db48a58dc9078a19a41e3801303ee103400d80130496092437a80a09b930fb4012867b0f5a55743df96bb075a39043b683830c7a38dc00d802102163722720c3ed1fa6226c31b96cc9c7f107421085a91f3618dc2cf4e3d81ce58c26e4c6690cf61fcc20d8dc90366536493a89df2d9a164c2b886189c6f19dc01081b329b24fbc30b82652d92384a71ac3890de6370c1284e31806e39f2717c3f306fe206cb098e569c5b28f45704e2b86ee557a714c623151629948ba84b101ea13b495c4e25a982103a710c41d083635ec28a84a30de20e3a70ec60b0f8243b270cd17d02ae15ca709c3cf0e6e2212708c3cf257925feaf3897f0aa5383e2ef80369c1b4d641fc8e0a9b7302746dc4e0b883a009400d842122ee18dc40c817d0b4d0a9e16a82a69c13095407a932a899f13bc2674e058cd219ec3f987f51c07185c700c737268537fe884933a9bfb1db415a4df98e6e4ffa6fbd275036937b686f9392979b0f645e64de986ee48ba6dfc1f306252e6e1e28b9a868b009400d834523d936e628a84a69b631f841e683109b57185c2b94d7b8a2a36c25e6c3b12c42589a5e2c2bd06c6200c9734bc3a5864b3a5dcd0f503112ebe83384c91de92e6e164837706212e4630b888097170f9c1a841c3947a2ebc33b86690026106c01080dd0e862c7406793e31dde3bfc47284c303852ca6276916e95ef1bc43cb4a359516) (ReplayFast.packedGroup 6 0x2a84a6c85fd0c8e267447286fb0d6124269f18a8a8df70ed451a818a883f191c4ce88e527c6107a358cb0327c62dd220fc40115a9070eab28a0903861ac4550815f083e27fc2ed441f8d62070c2f7841f2aca1ac4550815f141208ac37d83ed0bde22743fc86050b525cdc3d8861f224e19041ae899d133e239445b884f16324f8c5d446fb8cee19a439f46b1835e070c115956514121d1c33b86690d621bec39f934a8df706cc37d95651542057c3a38a090456070c35883ed0cee19a420e863b24ea1cfcaa985db0bbe5cdc2bb91770b265b240d3851f1f2248cc7b3907b1ad23f9410d83830d6e24248264a3d8c3e190237dca0904562a84ae285a90836191c4ce88e50df62c2428f8bae8df74dbc9f18a2a8d6316a4334867b18fe2a840af87f10d62191c1a2899d11ca2bac6c18a3d0df52bae33b86690e7a428c3dd8d7f17b91bee9fd8b1c883f186487741c38df6282420f822b141216a4575861303862a82575d0ef0df755943198aa10bde08ac50485a90cee19a439f9343038508e6b5d92628457559450486770ce22e9c6c38aa102be36946c381b51b560f1c12d956507ee2bac6c38aa102be2e9c5a28a090b521d1c33b86710cd2107420d822b15e6129c37d8b93024a0abc92b8239224e1cec9ff4b938d9a0f1c144870f0c8e5cac3c04af3824e0f1c12d8b9284570f1c12d83f71542057c33886690df22bcc1158127172704ac6d482ae95e7057c012867b17262e5c8939091075a1b5cb5d8af29b5719dc338877695d755946c38aa102be2e9c50486770ce22bac6d2c3f90eee096c08089df055e49d42c9834f2d992bae33b8671174e1ddc12d956507ee361c5508025003619ec6d283cf075a2bac89396bb025259dc9314aeb974e361c33b86710eee2a843028da51b5603845754dabaaca19dc338877707ee0f3c12d83ad0cd2006c00982af1b5648fc09782829b57096c012867b1dce376416a4da58cee19a4716873b1b4a10046f74da584b60f1c0978288972f36d45cb4d698ce219a420e801b0026106c6b44ba79412192cab286770ce21ddc010801301b206e412d83f70cee19a401280130cf60f1c1448283075a1cec89396bb21d207d25bdd43f081d2d1650485a90cee19c46c38aa10c0a2d1451e8bdd079e1ddc30f8641133a257c12d8a3b0026008406c8ba7018e4ab4a174b45aaca361c5508a090b521d1c33b86710eee369430f825b07ee181451e864117ba266c4ce83cf227223944af8ba70962138c07082af1b5202ec0c59379076a0eec3878b7b168a50fc8934da98ce219a400d801302660a0c11b923e9b4b096c1fb86710cd2009400d80130cf628f4094812f17ba0abc1e783ad050648fc77390f105a9361e3258a089aff5cb43234bd38cb21ffc4018bd29af73ae423c4187829202ec0c34d698df64ee220fc41f083610842ad85591b55282633b867114121dca684c3bf26412826440816114122a825f8ca3d17e12b86310862315cd170e39085c29563181431088af0c8a0e541f2899d141a509c56a4a33804a004c20d84212aa648740ab4a098c0a1d1c0af81bd15622aa45048a510c4628cc53e83ed07922b84322899b133a26844cf90cb11ca271445b8d090bde185c44e8a911b521fe4af38a6d081e0d741c188530dae2952684c3c926861c3c3c086d714aa1efc8778a750c6e507454c4ae1837a3622519ca0914a206f455484f908012826504815f156206f455486050cee19c4a6c861715162a4428287770c3e4c8c0d4899d134e29f447288bd076a579c041818b146a29b48728a74941306f4554863d00260084504850f01b22a2c0639606944f0f5cb25415f837a18f420e80250036004c20d8ae10c760fe4a6c85fd1a120ff49ac96b7034e06a407088812d12147c5548a0915322a445458a270d5a18742d58a5d02be1e7451993b90bb1342657081bd0cee19c4b708d090eee037a684cae1004a006c08096b713bd289e2828a2698730edc9984be5820206e25dac3b722d52e3e1af83b12cea5072570cae124312bae53e8d6914a12b861f68ae115a70f145694ae187da2bac570840e95d70fb4012801b26b205fc717801302ae2e3c03685ef15d6294454c8a7515221f8c5364aeb88361084575856c971f1fe45288a9914ea50740b688f3225243ac548968911012e262fe90ee897f13e425f44018c0a0ed42004b718c060edc2004b3fae76579a286c51f211911a62868505187108ae20e841b04563ac422e84691d4128ce42e92748457107420d905b1afe41e20dec22b146606f41fe8d08946708ac0de841d083638345b88b8f006e2e2459f83b514652e3e5b8822b1c1a18f420e80250036106c2ec86f10a2a129c5c7863b07f25adc09381a6971f18f40de83fd03692dc611581bd07fa18f459b8b8916e221646fb4b89883a106c01b8b3f1be92dc61158b370baa37d430285a9037a106c210861f09e619044ce88e5215205245c88572966f0094009841b0842185c3ef8e1894672ed43028b8f17122e1430e84ed0c822674472818b2bce28cca758b3696df258c4d04b6d8882137a59fc6f10a2a128a59dc95f26f12c1e22b8e0e96030fdc6fe4afda2d2100a57acfeb13392b261e78e130e6e5a94b64446189da1912115c22b11010d1651e8be4845706f41fe863d036a53640dc822b0a2a185c2fe834511ca))))) (q (q (q (ReplayFast.packedGroup 6 0x20c400986b115620ad498683ab0cb20d541ae81c286872e4401241bd82020fd48a1416182c200940de8aa10ba2194454141bd802648620b0c01302c206d2012c1bd0686009428a864b1542187cb7a84e9172e190448488ca837b2ae43258aa1004a06f430f83432dea13a428a8b970c82267446590cf1336430c0978129076e21f43878a0916a200dc88083a122852826550861f172e2c0a1a1c3430c962a8400981b50346362c5914343919643bc44085fd1212192c550861f068524261da80250c962a840de899b133a430c4728b85031629b45a880bb146a0f344ea48cb802629f20afc4d7108500960128af9154200940af8d8f00262a442ff803714fa232c528862326c6190c07089a701ea22f453289ff26062972465c021004b192c012466987ea4a2a012caa10c0a2b043108024897f22f41f7939306ba57c220ec633113100966c486451336430c01243439712362c32241c3876a368a012c01314fa2aa496d8ac0804300dc06f401b87e6227a009c1c30686192c550802100262b84322899b2272430c0128909006e10745738ad525fa006c563441d83860d0c3258aa10042004c57086451336432c01284bf22ea107225fc1c30686192c550801312124fac560441da1862cc43a98a088027004c1a1c64b0c0a2a82009c0370026186c7e940138386192c55086451336432c1f6815f1212004c1e3803716ae2dac207834311960df48ba8a648387070c6ca40218352004e01b80131766008420e8a488043192c55080131456180433481c31476242401b86210c8a266c861913925fa285c00dd1af01c21d4c96340138c962a840108013038612fc00d8a0d160e147c5a24a0d838624243258aa117ae2b745f58ba907ca548430093eb1655006e3258aa10042004c0af8ba90c02006a010c037083a0082334c1c30c9612fc550402180422b021cac395031500863258aa10c42070c484803715522a2ca02899b218644e497e8a65235e03843a996308037070c484864b154200dc00d8021097e042430f91af141a19a456d8ac7164f1d5c78a46698c8a266c8658b272885004e3348013004a192c55086050c962a8430f81c3097e19144cd90c3220a2b02334c0371766107631d8fd2802700dc3fc8b57002610740e1866894eb0f9c5c9466995522b04528954514c910763fc803728762b043ff80370ff250ec56087fd14e900960e18aa880271fe441e81c31212192c550803707d246bc12d837d176612fc009890904b600dc8d783e9078e597401283ac802703843258aa112120f1c3388669083a006c0098421042e068c0cd8b930b4e07d46c98283179302ec9b24bb38c9606ca5d7c50f085b0f8c2164025804a004c33d82d5234a43c25d3c3ed224d160e78d968720790df61f4911283870df43258aa1006e070c52a8ba70b0640aa5d3c37d0386192c55081bd03522b843028b0709d219144cd8b1da1862d4252ac51528c9070e48483c706fa192c0e1890914aa0f1c3258d5694ab006c009809f0ce224241e3837d1cae2c1c8a58669070a07d4aad8a54960f24241e38e57006e19c41f4825b2c3251ba1bec37d11010a36310828c959308c4949437d9212192c01b80130e6e4d0cb9b87931592185c583837d078e469c1818d56921329743258aa10c0a2c744ce88e512112c7658e84e90c9610245504b978b5237ea5c9c37709152e16af38a9096072a2c52e916f157126e61c4931a843b26e4581821d29e92e0e378887296ef0f24b0b4b75a23216cc95d4b6b806e39025abc3ed11352d465608d9f14c92c7658e902a968b008400d810b164700dc20e907d212a13747904b1d8c96367258cc3e30ec6039c9514b09916a21f2506ca0d142e03945634a0d81ea039c506465997a619645f5880d17912c0e7e782211ff52be663f8160806f00dc579caa10c97192c0b04aebad2e510a01bcd8b006e40aa566c10124592a660a78f5c94134cec75188948b0713b42798b8483870e246ab40378c3e070c0de858314122e0c01b878b0c0a2a644ce89a711ca22f45588acd07aa0f4c59890e516d52b365668b82959f0edc8b64acd97e24c1c1da818b17d6100c05d837129ca2be2558cbb327c62c8a54cc4e90c89160e30284e90e8e5c3c2c14a21a7a6137a2c1c621141218142748747299222bc3228b75159e0f7c4cd899d16a2430c89c888f0962138c26f893301c2160c9168b76941300dc0e1860509d206f43a38345158218844578645072a0f941ef899d159a2d5c47281a927ae28821a2c3c51bd100de0e181bd006e0d145758bf0868b00dc0e1860509d21884322899d11ca28245d4834527c62b2458c4a098e8e13a45048605115e1884322899b2186223c4cb87f907be0f944658ab114eb10742108a75153218e40bd85a69413070c27481bd0e8e2822575cbb30026008456480dd1646033c7724a09941229f2561c621111d00de0e184e9037a1d1c01b8a0995162b0430094c8806f00dc440467787be22ba01bc1c30f161e340de86770ce21df450480370036004c53e8a83079214549cf9619013d282653e973707920fa4433840e8df7073c766441fa16e07fa200d6bf2675070e6ca81c28457473444e41c3aaca282463f86fb038608ac50485a91542107c58184011585107e323899d11ca107c35849ff87ae561a37dc1c30456559450485a91b0e) (q (ReplayFast.packedGroup 6 0x19547b2861b0c62065c8a084d51ec514fe4da85130f622a1cb238a7e831b06345268495835628120c6c0230022055c534866b022655d40c6835d092a10f4526853f018e2a1a29fca69004600440ab835d092a185433e81cb0c6a06b41908a8d14e2053c30595e717222e8c7648ec511c62af429d8a950a7e17ec31392f8831b044caba83bb0cd6004461d843d149a2a345438607029e031c764818d1d8a06b4472854714f224f4176839907fd30ee30a866b00221f7c2b78c3b0ae217d421c8e438a22195261dc6790cd64e6cb0883cf0e7d26d630a86790cd6220c4c592ef0362145c39f488d8fbe55c224ac6152c221f7c2e9857110ea15bc24a8c3a863f39045348291a206391453c831f0046004472081570032223455e83f907ee05f45268a61136a2a347218a9502da0a42721c6372c5526d60e3814f0fc63cfc7968a95065220647ab488d9c8a29e415e831f038e223453083f5149a26d455a939b151a0bb43d892ed036926d631783d3077658ec6ec96231fbd22364468e45051e0fec0ce831f004600447208157136a2ad418f8023002239040ab939b1c85391618f8023002239040ab801922060fac1f483ed02fa298455e89b5156a5a24721ca8d029e3d124dac3bb057a071c0e28f591fbe3edc7c482e7065252b486b431f8046390400c831f02fa0c841f59102864329a41af8a78863f39044da8a69004600440ab81c7038a0d84529831f1e563ca419082e31e623914797431f86c2294c0e381c5063e0c8c7998f4305c639147a049b59c82071c0e289b5063e29a41708f9c936b39040e381c5136a3dbc1708a68936b0714721836105ca0b845298f71136a391642b96389c8729a4720c0110046072c0e2830f061a1f9c0ac4e3f8ce6071c33e81cb06a20d5c1f988309c6f2c5471acafb0f7a2c6a718caad14d21ef455a4e2d8c664d52714d0cb28853896b4783529c432a9438f8ab49c330e841a84e0f818a2962706c81710222994b084e0b86be5a9a386c72d1c16227c2f785f711120e943864e0b87420ea444485f30e19020655c808097e320a45f84e0586be5a2a6fec4ef258d37ee2768c809bef13e427d8c0a9beb18f427c92671a292e3615a8a91055d11b66f4926288cf08fc4ce445b88ce11b45c6845b1d3d2e1633f8b850d72128a6f7c24b043a2ba26f4c015001603626edc5af274937669d981949b9308dca954dc38c1e031ca984db58c1224ca6d5c3d52d9516562ca93d69b53189427b84e5888213926d2cbdd11c536763938d829b2b12c427888d112c644bc08e84cd09c201fc211843f0951155e21286070aad364e1548d8fa19a45d2268c607084a1342469d769228e1022090c8d30241362e5c9889c9b1320a4411867e9b0f4b6485b81c29b070edc9788404916b18842ff88b50d1910ae12d842a9aff096c8a1842b855e440421582829ad318cc0364bb9876a2ee40e14d4991ca433cb054c7f82925db2615d5d311c52dbe5b784ca97e318dc44c4beb879a221a5eed0cb22e92f5e3198615113a2e4c44f497fad5e45d213fc60b029e25fa13dc27b04fe0eb25e9c323063e3f6a5dacf8306423dda5d9c8870bde22748818aa0950719b41bd82c90cde198c5414ba9a8d241925cbc3cf274e246444487310cfd2e4e36088890e0a056a5c8c81b030910be3488549085d2e2603a9162970b1c14361867e96ff175c378886a91734e6cb0883a3074222e444d876914c92dae1db96e496a317fc3214b4593ea27ec47288f7166f065c46bd1c711ae496a598c6f30f29159e3188566965720dc74188309647012c6a4843d0d42222a009c0132dd52c7600991789613004ca664b07802651e2581c0132ccd1f4e00987d295f3004cac94af3802659fa573c0132b312b86009943895bb004ca404adb8026538256ac01324412b1e00994869583004c9354ab9802650d2558c013262102be00980ae9553004c9fa4aa180264472548c0132745255e00989569517004c9874a838026505253ec01325e5207e009881e94db004c9c04a6580264dda52ec01326e9294600992fa9493004c96f45a58026169251dc013233d28d60098c2a8faf004c3eb4999802626620adc01302b519fe009867e804f004c0134059878a3892018c03108be0162519c63710322262515c6030c422c2250bc35f2bc52646011817c8f8f00f44c846818f8e1a02096c12d2485283609780da881313ec2044a09a92e062a484c52f0b8a15aa465c2a9219a517a440c3ab074a0c32358cc7d19160db463c467badf233d2215c0130d3e4e8a045c0310856022a338c00f239d196632c86711de6130c7764671898e13248314659a1123bdc262906a8ca30dac203464b999a341c66744d99b3e43148ba442186ba5a4a20dc371080d0d0e1d892fe834b22f40b0c3b5010501ae3fe930c806f189c29285ff0c7e266c8618981111e13642c5401380262bca012c93b272500861ec86210c062ed2009c63d002606e4009802502c206ac010806b006e2cdc5bf403782c206ac55080250042187c01b85a90c0a190c4ce88e50686106c21090a9029215cc3ef8880834713ccb67403780420d0c012841b084228cc2b64021868605840d58aa10042187c87786391b264fc44cd8b1d02c20d0c87781a5034606ac0108639033e2a8430f89a7117a2674472899b218600dc8a186710cf6) (ReplayFast.packedGroup 6 0xecc53880830346250a171c163038e072c0bd8353149a0f44b7d864882fb41dc00880190142049c33996390cd61be40e381c90046072c0d58a4d07ae0b8c0b1817d1dce2984184835307e62af4b7d95c0861320b426c8abc85c70f5c55682e10ff20b8c1b38a71105a2af4ac493dc85c71fe41eb82e3105a2af43e481c285c70ecc33981c70cfa29c44198e2d14c209547e78f7b07fe0c948c442e1838e0d5c2064109955a004400c8457014219cc011867d152a04240d5817f149a38fc538883706ce200c0b68f8682132ab454a85b50022006422b80a10bba2a742798b5a8007155480196390de619e4335873f043658e483b86f30dee0b84095821d038e004401181c50006217452c8109063e0c4c98381590b9211bc4d78e21176a3e046f890a50b122d62084d63910ba071c0e581c52ce20fc4b83815d0369000e10d963920ee1bcc37b82e1026204ac10e886f0212000c5824109ac721bdc3358011021210ec81d96112c721bcc7104109ac721bcc10d81c506122ba471093070212221418f81b5075e546c7d682e308a50c2681c8fa72016408c816846b24ed0b86098812b0cf219ac00881c510c6215c1708e410fc21f9c184873d08760c8452c8e211e923e9c8059023205a11ac4594321838a3fe4ad38ff31fee11ac58242e1843a071c0e5815d036a49d417083a106a6400c18fc32114e10b8633c86732cb21dd4011801102ae07240e581c5075a0fc418f8b33164a2d745b4875505c110365da8a708447188c1e08488843b088c1f583e7162626441d081cb038a0e14187830d17a62f840e38bb510ae103410e8a5297a700648a4499184460fb455e867d04460fb41f3867310662f8458983e913220e0c5298bd30ffe2ab25e9c1c71fb607ec53049918cfa088c1f683e70ce620cc5f083eb038e26445dacc3b17a62ed47bd4bd386522f4c7e74c3ba0022f4c7c14991803226425f0c22307ce29c20e8c1c7038a3eb40e890029627088c1f58a4d1626088c1f68abc977f0e242aa4b1384462efc11183e717c229c41e88b1314d12f860e382230c5e27d41e888f117c2065a170cfa91e960b847ff4be181c20f445dd8894977f0fa45304bbb8e8e160a589c2bd2cf22962588c8eb25192bee3a38792881b0e0cb1c42238392072c11183c90759088e7128223220610345dd8b13163618441e28afb038a2efc58a815d162230ec4ce90aa977f2c6c1e2866b0cfa20f471a87f3177d2eee5f083c5163619ac33e8bbb0fe638dc5df4bbb8de61bc45dd4be1838e07146f74bbf878a2bec0e294a520ae3f340a48f4c9777004400c80a4881b088c722840d1dca07141368fac95d33b8c1368faa881b004400f812b01ad088e7229103081a41dc0e381c504460a46aad8ae884470f1483b8011003e294c1118b4b01ae0a445344223838e071413682229697071c0e28ed51cd6087c7664b47967a2f845a587c1177d2cf65dd8b3d0f762d1a72dc101055d39260e28fac844739ec7cf82231f310a4620681c7038a06a41488e491f3e3a2410f8fce9c930dbc5564bbb8f7a1f145dd4e45adce40ea578c1c7038a09347d2843715e12e2e0e481cb078e0eb25a1c14f14d12cd61e380110392071400f955888df071c00c8023039605fcac1818288a72cd45a690bb1685063633c8673113a114c44c415d831a28140ae8e4508de0d74203893d11ca2e2a0aec15d156939162378a790816389620691029c330d7c2034ba39c321012237ca69031a2e8c0d68e4505230a440e380190046072c1f38e2508dd0a460e28a7105220d841e38f9f039e29625d1c15d17462ad2723d3af2bc939162aa8a52974729a41de8ba314f22a9472290bb157939161de81c5172230ec538893d142d30ee86788e5077a30ea5d1ca79031a2e8c5024e199c5224ea5d1ca69038a386455e863317224d545d183d307aa2c9270cc3bd03fe24f447290cf1877575caf54ba3877a2e445c588e5127a0ffc1af8a7097174a2454349b5831e06c22aac1c7002200640e295132c7114fe288946488df071c0e58b8a88c70f5c1ec8ae28217006400f93ef02151166313930d275e27d2229c3f70eed06360c680230022055c0d581af02ba00645348a8d14f229341dd85d308a60f5c0bf8a950c5211645c88a71064205b46ec445994f229341eb8ab514d2071c0e58abd2c76551c9ee8a710ff20d6c1f784d914c1114e30986790ce619ac33e86310a5e19542b68513002506360ae8a692c7e2ad20aec6730cd6071c00880190046072c30a81090b52174c2e685d702ba10ec229818d08c629fc5348a950a4a194c0d5817f149a053c13f87e308b21ec453880a5110e0e0470c44638212175c00880190142063433985cd08a6174c335843b004605743298a6914fe053c22cc45908c63d842378f5a88c7117c2318f5c88b339d473984591ced063608485d31519042653480110046055c0c68c3b151a14fcaba814f031e006400f8a052bce238c86581090aaa03941e78e0f1d7d15560e481cb2e3e510a29fc53f0c2a0064305814f031e19cc0d795e714f2238c47383d72196430c4be85550caa2d9c30d8631157a06540cb8a95228215fc2c08f6109ae225a2aac6150cf2007c32689b50a261ec425b8a8714fe17ec21285230aa914fe305814f031e18543398019035e579c53c88e311ce0f5c865897d0a7e))) (q (ReplayFast.packedGroup 6 0xf4c00990bb17b1004e00180110046004c518815902150c26308835d076a19ac00880230612004c21e81590216116c1ec8bb90346215c2a6854b20dd215e5ce89311615116e5d88931163d0c261ae861114e22af41e9845b08b109b642b8ab5000619ac00880230cfa09b4148c7f302ae43440c6426d86ba0ed40e581c504da20b414881d90612100c0d1893d0f6223946c0831485230d741e58aa505222962136c61106ba2af41ec845907960bfc180826d21a22edcb978b0a90af215c1ae84071276430c55e862b2619215e00183fd0022008c416838d0722215c009815902160422009c6790ce619ac33e86131212004c22948578cf219cc335867d0fe20c14309852f08a615b4009c511002509b630583b5038a068c20195312dae253449e88e5238e05242a5810b1f8e09b458a440d91ca103224ac611076a101451f951883774ebc478409f879620c2001c09f156a184400181bb03b22ab442b836d14d20f2c52c8a01154a505c24a4a019c5a298485a849490af2ad404f80030376076430888571c620f2c52c81ab1752281242bd6db21ad06ee011801902fe0ed40dd8aad14022a5452683d70c52283c42b93932dae376416b893b127a059c0b590cb11ca2cda507caad06ba0d9c71f8a7090af18441da885713de38c443d4857876a22f49c98a4c88b70f2c22d4291adb6439a0c6cb3d02fa5292085c1cb038a47ea04fcab5000618cc1fe86730022008c0e581c502ba4cb404f82910216063444e889f141e473450e815910ae0c5250ec6790ce6071c0e486130caa06c40949180941f000c319932d013e2ad4148815d1c82215e1e586110612116e52c972f154906361d083fd02ba042c319932d061219e4339866b003219f4720835d08b6063442f81b10262144c8a0801315e10636319818c88b70ed400880230396071432a861302b2577418a410b8c66116cb63810a85230ff4148809f0361116e0088023038a215a148c0030c6605740088023038a116c1d083cb113a0a4442bc5d302b2035a148c0190ce6450428b86330cd6004401181c50caa5b9c30991ad02b2215c189838710be5134148485790ae1e5a22dc51702ba18cc339866b0022006401181cb038a39041c3810b0caa184c8d68159062a2194a2691410523029422d8a7e821739040088023039607142e988672781035e43088590625027e001809f035618cc99680190046042c0c189de813f000c1fc867d02ba19ac33981cb163a18cc9968ab50c22004400c801f0356035c5078109143a027c1e9829115de03145a54a1d8022184400c8109013e42cc148c1c7038a0a42507ca37143a283c38f83d31b052916292827e85730d949d94003956a2af4001815d05720d740e286112dee07fc51fc7b1127a31fc18948318396071418782e19af20c3215cc00302ba19cc0e38019004619f40e582e10ff220ec1bd8e4107420d440bf82b917da18440ae8e4107962c7c0d58ba914890ae6011801902fe057472083cb038a11bc5e58627163607140ae846f07b239041e583a1038e00440e4801f106206ac06b8ed727fa066c49d8ec32186225c3a3829705722cb2418c0c5035628fa237c3d9076a184423742e18006057417083cb156a057455e845987b220c2170c00302ba11641da8a9515c606ac2318abd080624ec86182e095c72b8c55a83d9076a1844201893b21864a5c57f90b314392b8e5f68b69163e29141e995bd283128c658d9403175520c61da81cb038a18440d19471177111be0d192c5177111660e3837b08dd000e0018aad0cfa19cc41881c708b20d74237c46f06ad116655e83d908b2361c5e54459957a0f6433e867310620ed40e381cb038a184422c81a317721ec43de814916820c541d083cb2d622c3c5d481ab146111661ec8d8680070ed40e581c500062fb45e78b6917ce2d441e98161034624ec49e87b10f7a432c4728b4d283a471c5718149062a0f2c58f941903562912001c3d90006070c49d90c316864b6494f8b5880072ab41ae81c506ce0dc45b28b5915de1ff422c800296a32da41b38be696872f1c94b8b5e9667195428b81b0962724ec86590c311f52c161db942d10f52ba61db836d1bda4462565d12d2b552a762d98fc2947b1c3cb4149dd8c0211824d7c60329e1068eab58402821304240d1499182da376a47dc6db2b6e4cea459c8e327c5042610e8a7902120c8452c8a611b562a1a431c6310b4121762dc8b508ef713a4099430987ae0f4c56541a38346000c1ae8a59149a0f5c18446ab9e9e40fc1738fac8aab0f54a0144538c62171432a443b8c06190a206d1c7064b05248684321838e07241fa8e5a863f188444a4309a8062a1a084c10914090b8e430927485c34a5c53841d987f2440a0d1c21d14f105f65a18a8c8213044c008801f01ae383c77240a189f628f2001c21d14f2028400190772c72086c5568a7f013a1bd424c8493093e28145528109038a0d9c1b6817d03b2068c27e8fc083b313f480341a38d2200f40ec88fb12061dec78891dd0d561424808417d838e13f47ea410989fa3fda050d07708ae58e400186cd043a29e45568a59076604240be8a9d0b7a028417087f9034629c41b3808313ba214a0d1c7f9038e072c1a8882d07a22af4ac49708814341dc008801908ae028409381c903463b9c0bd82e314c20c2452641a38b7a) (q (ReplayFast.packedGroup 6 0x4ac6ab401f806a000c52981090cf219cc0e4867d039606e40da8321003e1f0c1e7967303b20fc40ce81a10eea0ca200fc03514a604240088023003e03441e5815702163d3a00fc035007a3d3c085829106ba007a085c1c51f5a19ac33e87f30dee29a200fc00314a6042400881c90032071400f90bd079643c4583810b0e1e02ec1e887b129da28dc5be403d838a00d40018fad0022294c0dc8c7f0cd6042421c900f007a06d413386730392008c33e815702b20b5c85e83cb21e20a441bc83050a7a1c3c0ec80bb106640fca6390410f361f3201aca53021200440e4802302fa43c40ab8a69006a0714801969f1e9d00d652981c9021205f4878815d038a29a4008802302ae044c33581c70d560934098809d024e10e4772902b006a1314807403594a6042413381c5206e3b947d68f1b0d1200d2355c1c510ca1aaa37bc2e7207d05f60ae8a530cd6071c0088023038a04ac124824d070e1bdc434886502ae10e42b8817d1e9d05760018a53177e06e2001c003038a294c0e48109079e0a0caba815d0f861be41ae8b35039659cc1e880bb14f228c45434b35835e55d2001ca5302122cd4001429194a6072408490f1038e071400f8249052204ac8f54c7f838e071437a939098774ebc4ce4b35835e2cd210ec1c9038a47dc10e4bed917a07fa4e1c71f13852f9e30f84f922d92f864b790aa938713e430189c297b30daca014479819e4d7c9f14035815600d223ac4791af6424423a8eb297a71c744a64bcf8e4e2f2e3068d828007000c53c4b518c262d425e3c7bd2a312ede3018408976b0f2c7414bb1a5365c825d5c52f0b8a16825d4c3f52ce52e860f093fe973b48ec026c04d0ae12e2e2ba900896d34b8c109889896671e543828796907318c45994105820a040c0138af910712d963798043849e010c1254b5f838a009c1308a3b248e0852451c13500be228a032c135241201924e6c9bd13992d763f3886e96b7205416883548aa7182c0a785528a63185c3ef96110e661cb4443886b07461b74298867e91b3183425885ec816702cc46c4b598c6a06c25a9c6950d26220a5a8c5d11c852d36007800b03052d2e1ec86212cb52d1e28294c896870fbc12d82af041a0f3c5a1960114a12d0e1e783ef04b63c646bf4b41876a45aa59ec36d14e12cde49d8404917338343ef88b8845f0fbc1d582d1171900b6117802c927f0ec449f4ae786f62b9a596c1d91db10a661ed829888df13ec237499187ba2642035c62100d52c960a78e1c868f0e9c1a344538c26114a446c6171119010602091508acf17142b34691878e559a0edc69103b52b1e1d48ac684df123490841fd877e09ba0dfc1bf03f92c7e1ed94729553463c554431b92860c6a58dc3ef2ced2c561ed96a29627072cb29493f86be24fa587c3bb21c12c2e1fb95ae95cf0fbc573404f9a96013a57fc3b1270d2bf61d8938895e31a4c8e44aef8c4a52ca571c3e32a012af63498eb4956b0f3cb3549d786fe275a546c63715192ab631b8a9587920fb454a4aa585a21eba54acd8b1fa52a366c4889c94ff0fb49ac4a7195fa190a530cbdd133529665dd88ae949b0fdc1d64a3f824a0a0a51bc0110032008c00f9531146218145d041d796264e4a068c6790cd61cec82e4035806a03440eb42d9857a0b62518c60f2a6128760e38e491fba088481b46f98ce619acb1c9077013a1be2507cb8b043928163fc8e0a94031ec470249d98c3e45b2484c605076a5c0242bc3cf1bf120c61af940290330ed46cd43299066071c7ee8f852082160c1948b248f870f3c39b905c8a9b071c00c81c523ea556a24ac4fb28f511be073970288c70eec9eb445b860a0e3222cc50929aa4aaa0aec20302b910363018d82864b0ed43078188861316ac7e143018f861edc3304291839607141e5830c831b0f0c04fc3650805004e8619708800700440118003002617140ac809f02fa17342e28b470cd619f43f88f6c813f2ad43088003002617142e6830106ba19ac33e87f1004600440ac810b0b52215c55696d70f760f5c1ec89d90ff2116a009c0030026063455a809f0522071c0e581c5061211bc418832507420d4c4168abc864b07141928aff12622d4a192c3b507a6578c51f81a286130c24556836714e10c260e381cb038a20c41d090d306a620b42318494860319ac00880230cfa07140ac949a85232ad40c680030cd60044011867d0521027e55a818d000619ac00880230cfa0a4455a8013013d06360ae80131c820f2c55a8a5912622a1a009c00300261fe40c6815d06f62ad453883d302ba0dec1ae83b50022008c2a681a302b21ec4184418d800619ac00880230cfa0c043f9815721a2063455a430180060d741da8301156a293455683d727265b5c0d1893d151a1ec4206430186ba2ad430881ab140a2ea452c83cb08b2076455e40138026000c55a832502ba0dec1ae83b50022008c2a6815906121ec418081a307a2440a184c15d0396071418a83a126b205741bd83088a9b05743088631076a0064309852f0fce55c46a485a10292452449e8bb90822578c5b4432580062ad419283d907ae004c22d446387a60f64231817b16d1116e526927515790c961ae83b50806068c49e87b111ca433c8e3814921a206340858857253a2ab2136c7b10649004e1ae8003076a09b40ae837b1032216c1848b6517da) (ReplayFast.packedGroup 6 0x25c44bd851114fa019c5b9862d149125ee0878a6512f62d9c55f4a2392d62994087897b0a262d9c0d78b8092e3288c0338a4692d7043c4bd8415082e29f45b384e90a262a2c0728a290c5a25c450a83f726a20d343a383cf09be28447f5896a95170f5c5414a878826105c955860f1b652a0e20a84170c5a456c0cb4a7d957e2996544810f14ca29e24a3c60f128e4f8a53cc62f1167106420b8aa70c1e4b944b988b314b529963178415082e13bc98087532565297689784de9493104c20c84170c1e031c4b988e312ba4aac266850916f128de20c84170c1e031c92f49f38832105c2f688f9032918261db939289fb1c746c1410f8c5a2adc08784fd07ae0edc4f9949509fa0f5c0ca8609155e184453c49f3956e043c55f84fd0c222992304cb91146e29cc0b68a9689fb13f453d81af140e18b41e186090832105c6da897311e2238c4f194ab238e419492d8a630a96296c05d887f0e1e448a27eca8f0c2625ec4f9862d09fa29724f9c3e50c5e29ec20c841713e513f6288851309f927ce0d78a070c2227cca2144fd949229f45d284fd145129f627884ef1471292654484130832105c306897312ba132c38e8a4916f129e61db8419082e25cc49d89e32726212ca784a498c22106420b8975225e105420b84df09c21d1c072912b14721d4c52349778e3a4eda087c977152e2adc0878aaf14f22a3c3168a4894f318c4209841708a62d442748aa7151229b638e893894d3104c20c87bb0c12464c9ef4a658832105c5f685ec821f28dc55f863112f6299432a85110a262a9c0878a0694cb18bc4bd8419082e17f42f68935151223b44f69289140e144c0d78a7b14a75a0c83484c7211928de9ac83f7146e298a4bbca53156e25dc3068a8894bb290c55f49778c5225ec20c8415082e17b44bb893511f244a44fd89ed283a162c53987f914ba2a9c3788b7f10e61ec41bf94f114f529765c89301157d294e5298aae8b1b200c1ee816d0b19294e55b861114a51fce3f989872e41294e3148419082a105c4998935127a260c4f6858b0ff21ff455f8d6914f629461db83d72e6125ee2d485d70b96174454b8aaf151e26444bd8a7294931824524497b8c52106420a8a510b16260c305897a94a31fe43fe8185157d29262098419082e1eec94c897692f7105c20c8db5156e18544bd84130a9e1ec43e08beb14d528de50e862d0832105c308893292e318b407a8415082e13a4270897111f245d250ec8f122e9283e31c92cc93a309e417e49c183a2069a3a2c4ed18891ac63a286b09073173441c49998eea179458c46f98df2252e89884629293096c0bf94cf249924ae12d92e116024f549e288171022067414448b987b64ca2423c1dd23610a36306828c903f105c20c89328fe7178c2f087fd0b151f5e1e1913e88bf12c40cb88f111ea257c468912f099a047422f84e08fa70d9c1b18cc48f9b18544338861110e0e84939468599a60d7c67c402d8d0a00b23e3c6e503ba42f455e92a504be1f5401a47c387b20edc21886030806211c425929b2e1109ae1cd826b14111dd61f184fb0dfb1d8c45746f98c020a3237bc3b32e011ace39b87928d570e14b4480a88d1f2d341ac4689859250f233fc3f7222519f608082b28cf313bc96d8753138119ce38e8bca8cd7143c9b44105998e053c680400380060412298c0030a61196e00188b88b4b000c5a1458980062a522bec003155915360018a8c8103000c04045478006362224cc0031709124e0018b92885f000c5cb434d80062f5a19ec00315050ca600191908643000c58142ff80061f4a148c00315f109260018af2843b000c57341d980062b820e8c00315b9072e0018ac08393000c55c41c780062ac20e2c003155106860018aa0833b000c545417f800629f20bec003103d05760018a6c82b7000c532410b80062972084c00314a103460018a48814b000c2d2407b80061f5a033c003133100f6001815a806b000c33f40278006009a011c34d110d007e2929192803312c457740118ec63822001c011043a000c10d854c8023000c10d86730cd6071c0e481c5003e006403d801107260e4417f8a1d2ab60cfc17986ff0942124c19e85a2802301ec00f8011004600d40ab401980ce007c001821b0ce619ac0e381c90032008c33e81c5228201ec01e8393072205fc18282ff06323eb47ee8a1d2ab6407481f8f8516561adc37f919d2082115c250900f0b121f1c819403d80f619cc00c91410006287400f8003043619cc33581c7038a219442f8869014a1bf47d68fdd2ab600f480e903f208240cc22b86b709320c642be87c7201d029600f80030436071c00c81c50de247fcaad407b83a2000a033c00303a2007c001821b0392252c00f80110046019c1bd815680cf007c01ec00304360e2c01ac30505ae20f41ae80030436071c00c81c51f5a3f7450e955b00f640fc347886923fe126424990412066115c807901d0a8e24aa00fc0030436071c0088019038a3d3c7d68a1d03a2556c01c801f107a219442f8869207e410481982e70a961a3c3cd87cb13a23c44052845709324764807401f8006071c0e2955b03a228747ee8fad043619cc335801900461bfc8ce84570942124c8079033203a10bc03386b71292460c8f384470d663e142bb865b2081000e001801f14a604241e3821d038e0714507840b0492)))) (q (q (ReplayFast.packedGroup 6 0x16824adc3d529b9251e41f887a82bb18e40ae81a692731b6c26b86448c17182c54744138826105c300850516de5012424c5b3152d1fce54785b9155d1d8655f8a8f14fe182e2d58a968b771da45f845b58c6e14bc1fc815d2876069cb4a859b8b4e171c938458b8c3e2ca22c4c10f153d154620c84170c3e48a22a7c6230829140e3b48a3281f303f407c802689ef180c565911888ff185c2c4447d90ce221a20ac419082e48a2191c1fb0661043e20a83230a7a11f40878502882b13dc191860b0b1611fc23e84130832105c2f6897311da25e4af385510a9e05243d88a9714d62e6c20a44f789ee2afa2c5c4f708fa162c317862917a1162e27b847f035a11f456c862715c913de2c5847e882b10544068a7286470c8c53d84f7157e162e0d6858b149d105620c84151091162e0338ab708fa2a5c6b487f90c66043c20c8415082e18a454086110bda207c47c8983283a162c539932d143113de23f859b155e2a3cb44810f035a06bc2da8611172a2b7c52083e509ed16d65278419082e18bc49988f114a6281a2cdc47f0b76043c0d685b5149e10543f9859a8b7711f454b45b58b6a2a022cdc419082a105c31387fd1309132e99d84d70db511f623e847f864629ea23eca890b3606b40d7847d0b7606bc0d68413082e183c26589390e4e25c45088a0b148e0a841f2847e8997183c0d781ad0832105c2658a47148228e4505934b25ca18bc38789471421132e30781ad0826106420b80c7099a258c4ba84cb15be18bc5f745bba2ee1d82265c067099511f60d781ad0b362a24087860f14da16ec23e8b9515a2019c9a58b990e1e18bc51b45bb8826106420b8a4112d6282c9a5862f0e1e497223ec60f035a104c20c8417018e13344b0896712c6256c476846312ea11f453f897b12ba1c3c317934b15bd11f60d68a4f0c5e11f45f1806717d111f620984150daa11f42dd8ab722fa29aa4bdc4170c1e104c06384cd12ce23b42318a7f12f6257655c8bee8b3706bc544810f15522a24087895c89974d2c387897b0826105c5ef860f25ca132c2cd8b2092f718ac51b4761821e1d84554895d89d628923b0c06712ba1d845ed897114711d86033895d1c5a1d845208adf14920f8459747618826105c4bd8761141525ee4b88a1f07ba11fa4b8c413082e1d824b5c323021e28a44b88ac114da29024aec6110c1e2eb24acc16114e509b686788e5238e09b486b48b38c622eaa2ddc5bb151d13de27b8a488d9b16049ee432386462a222d6c61112f512060a4832486472a2c553896b064618cc9aa8ac515ba293c2408a628a072a0454785ad152d12062758abc88ff2af450a432386462a2c23f86130902140c32a861b1165140e54586cd17be043c28b85028adf184c32a85f50fbe5844bb0927f0add1b36366848112b22a2c53c8a4e92b311fc309832315291b3627486cd03562a1c50346cd8d9a2b9a4a3c0cf24bd1b362748481021e4b9428b862b13e61b345088419082e251a366c3d91459140e2818b9889032a2c553896b157e043c54084eb0c56296c4ae89590c1e0ff420984170996133438780bb0362145c20c8417126a24cc4fd88f1149e1b6c0708413082a4cec3a3879102661b3403f848094b7183c20c841715c2106420b8adf0c1a18ac4b94a53aed2293a524ca2d15bd28662da8aae8a07140c523447f92d62afc23f8a8f149e18bc1da86071516106420b897311c6278c192854b116621ec55b49f393e62b4223fca8b154e2afc50c847f15ad28b60728a8288ff18bc0878b870826106420a84170c1e0ed42818973126628b4471895913c623c428b906927c61b6c05d8b0d01c24b945e0813300fe541c23f4a19957e181c20c8417149e18bc4b9893311e2278c471832315165da450c851714a6292250cc6070832104c20b897312f2153c3d888e30646043caf393e314322ab450849f38a06282a191c323157e2b9c4f992e5021e296c5348a80958b0f541eb8ac494d3183c2098417019e4f8c474896309d613324f9ca690b52043c20c841515022a5c55b85030c1a281c0d58a4f0c5227cc40f818513061fe42c54849903e21224f9c3d713e5140e2818a8693e729cc314816d13e52b9e5458aa694d32a2c55385c5151e173419185a9155e29a455f8ab722ee4b945398a5b07a60d9ca014ae18c5e25ca4b5c1ab15c10c8e191896b15c3281c543810f1553140c5404a49954e2adc97293e314b50c8e3078a490c5e0f642d484130832105c4b9881f13e6238c49d897913ea4f7455483230b9a2a3c54b95e70a9e15449f181c32a8e29ac3d8814914b60d743448a728647104c20c8bbd064a4f8c0e195e70a9e052458b835d06462d243d883cb25ee2d82554c5a908261064547854f1082070a524c5a90ba617145248aae95172a2c3168aa895bb043c5404aa995522a2a560c5010a122892545ca4f15162b02536c413082e29b2560c1ab140d2af607a8a829573080c5a74aa98c1e0ed41eb8419082e2aa2558c3f706992ab6027906e92d706ac527410f821e06ac4b54aa9a84617b2550d0f906da5b6a54ac6350ca92a360bd882d2d292a2e2848a8694fb2d6432a4a4987b2292454b4a658f8209fa524c419082a189c3fe958d25b1288e961940c92d7281c4b58a8909e22a1a4bdc3d9076e2ee413681a292d729ec0d6810f949e043c532896b1446) (q (ReplayFast.packedGroup 6 0x2dce884930095bb039c56e4b7181ce13c456e4ad987b22b62087c10f23dd2dbe60380db168a3b925b0c8ad131d2d663018645225a4c7a5aac8e521812d3e477917496931b5c1b78854968b031c0628dc09687143c7274aeb8e8e03943168aea962f0e0c0ee8058954f2a9c6974abf8e8e2cc2467c8cd119e54dc472839727ad2a9e5538abf180e2c5c6884a9587ae0edc2028a9512752b760638adc962f2c5c6988b3987b2537259ac6f310d92c5e4ad8cb71c5a2c5a597c895261a1d643ae91ef0f36043a4dec1dd21792636a0c80e72649043e4de898c80cb043c03248a3821e228a180c10f06012cae0878b4491af043c46b48a9821e22a23dac10f0f692ca60879604837f043c0df4009821e0022458c10f11612636087898c931f043c4c749ab821e26aa330c10f0cc1229608788a4915b043c45648a7821e229a590d0b71b3d2c6612e829095c314445704b0d87ae0f546aa4abf961a33cc5538c071a222afc1e18e2d1a6206b463483e529b52c5eaf08d2a961b33cc5538cb7180e06b46348b0381c6523257cc3c70d22096c8d7837d047a1afc19d946a95e7175cab64aef81ca1652573c0e10c26174c15782b50ad61b143b382fe95cb0f2ca0d81dd02aa469a570c5d714852b7ea06943729692b76857925a95b30f546f14ad7a81e519c1bc948895a30f5412a941127f92a9e55381b895971bcc7814aa7954e34a2562c2bd25912b06b1990d51b3d2ade4ce8bb6954f2a9c6978ab7180d270e1e089c2956f4dac5db8467193d2a9e69781b3180e2a9c55b8cb6957f301c69595e11a212ade31d8fd30e8e187c07383c3156d2af686792d0957351845954ab78b2a3442557c3eb15a52ab6a5f834b2cde0b52554c49d28a12a9e6978c07196e34c43018774954b143c2838e50939b0ef4244499989f626623e5d1ef139a1f2a54fd10b13392a5e16492ca903f0ddc40f4a95a1965da243cc7b110f12a3e3b184ed25612a3635d879495171c3c23c4a89902e1072543c62d150d211e379884710e5011e1e587e503d21cd402341f78de6080c1028381049627dc5b291350e6607da543c75701ea45d48ac8dfc9507072c0d94a8187924c1c3f0870f061e073413a4a7b8c4213b4258917501ea1d8c95c4a798bc217a43f693bd0ae21c3c9404a75ad961c8406793e307365284ae74a73927a0582536c3d921724bf2535c25b2cba3b9c3a380e11bf905060a08a4e94d30e4c1ab4a6387b20ecca8649358c0624d252dd2a1225a2172529c3d522d9293e03b818294931b048f293bf00c64c1c16495b49483590c4ce4a3982fe0ad251bc4ed14671d8ca644a2d87865c0250bc4f9142b1d4ca6449e789f20dca4acc0e910932394867884884e30f8427c80f504e1212e49d899b13c6100c21d884b135d24d698f912d08c1237e1eb96fb22e9212608783c30c22471c0c59331026a00cc928432787ca432c8618327125d207e1e282c9259610523f9c7e12ebd07be0f7928517391fa616483791ca91d861db9295216e020a380c62f07ca0ec4202893b2186225486586db09ae2dc2305c10f0776101449e88e50c2254646c1925b238e1c040559605060116d657a94048b130e0caa645518c1e0f9451893f920d1106608787bd00be43e4a5289ed026a053445d817124b6279c46f441591e227d49ee95c10ff2058c53a4413876e4092087c551083221242a885a91482043c2098a8d0b12106420a86050c3e16d432289a7117a256453d45b58b1213b454444138b12154420987f288ab1b1c22a441988262aba20bc5470b69104e520810f0822104c2c4861f0b12181420c84170c1648a2209c10f08221fa42c48a97156e1874b08865b0ec21c3c2098aa68ec31d8408784152736546c8be83af16aa2dcc50b8b388fd31fa440f488391c6266c4f1925b2a0e191240fc3c30b12181420c8417152e18744b988e31336278c92d8a330c891fa6208810e8ec316243028419082e24ec30f8972821f043c5274415821e293c2c486050c3e207c4ce8461082a2adc2c486050c3e207c4ce8bb7142915462c486050aa110563f487610b12181420a47e98c3e16223b0ca2d157e1d84087847f0c76293a087c10f146e16243028623082e106440f899d126a27b408787e9276e11845d647e98b1218143118417083217b4476818b103e267432284c71511153e31b852f0c2e220c44487e9074215349c2889e821f153c1fe818f021e06d22a7ca390a9e185c520857d14f529065168abe8a9f16243028a410a9d291e1e784351a961a844424a41831e043c0da8761945a16243b087f294731624520860b1472063c557810f2d1206d2520c5890c0a153a51cc5890c0a153c424c8490b1128de1e18ab69467541c5444a2d8b12181420c84170c424dfc4ce8461151128a61e48320944b1ba43cb4a1f8e665cda50cc61700f6220a50ac1a9145111568a0845500ea277a508c86d0dce2a9401a4a0b85fe21b437395f70069281e40d932d0bea281c8e291c30ed21d940ad96150069281e16893a893e7046c98383cd0fc217c42f787330e5a2ecc0d083a70f5e22643b4815a930b14c4399872d13072074409803492f70984148497986ee55324bac9ad23c925c61da816d0c523762450c3f3104a22824b5c5352401259e15e8363065525863b2870c92bb1ce4445459ba87614bc31d89df0b36) (ReplayFast.packedGroup 6 0x1b9c36e885f03660f1c31c83eb0a6a0c2c2d04ea9870a29fc753866f0a5e146c3ca86c3129e18e40d94ea78a3639d2752d5fd05113a863978ea09d471e5c5998ea184920bfc43542219fba40dc1108fac9d33207442d8e989d3f128c2558e9d808a5c5a74ccb9711093a566908d3d2c7e3342185c30b0b393a469168b809d1b096c1e392d722453a2e91a82828eeb31dc3ba8c8e9d1314bc21e4e87851a34f273fd22d036539f60cd81b29cf70fa412d83c7224639ac4e7873a9c970774a4190f097df06cc0cd96948d1b173ca81810d0de219bc73a84e91c962fbc204899d219e39e465a868d195539e61f18a589ceb1e54599877c84f33e9413c94e89be7217c3cb4d63939237ca45acd631cea021473b9563198633a467588b519bd39de65a8cab198222d465f4e75998e343468588b51a01358e63c8c83191e32346b188b488eb11d484b40079d36403c0038f4e9ce732d42db8cb097030fa41e391af1b6e2e04888910f23be28d25c0c3e904b6498c8d7801717012f7e2168c6c91bb18f427d8bde88eb11d446e4e6da23647d2290c63d0a4211a48154e6b85121a7c1414e678c4231ca29bc537075914d629a85371ccb52fc01a4e639976330462d8bab196539864c196a9297d2cfe30285b7167d396e6758e051a4d395625880f527a102461e180909ca744c49444e5181ea3592727c505085902464fa809113f5390653090aa9b631f847208db09c9318dc9aa4bbf84b60f2c4a88285293e1e3c6f481e7177d39163ca87930dba0672721c3111c8357248bd45658c6e1cc439c8adb0a8e159271fc3cb03ba0de4a7294750d4138de3f286e710e938d612f80349c6307a4374945c959700fc8d34833870e2b2a350c3cb283d013e21a86a1009d1b1e297859d00f2475a243c6c7079620ccb0d8675059a0c542b8877d03ce121c24187949c4b1b743c84e238892253a6b3c3d907a6359a42ec5e710b938867308e652526388a70fc5b91a1d387631c83f9113a037ca9987650a8d385e3dd9518985313e46144a2fabce33c24cac6050c3e031c25894b1145e26526e5d29d0b72372a70ace172bce39926bece152bce398a5d4c3cf0be214d44438d7d11111fde12d8ba88cdf19bc331881d0fee21aa08cd02b1e36046474d4e0f8dd61e42706c0492349312e39b9610985b346c2318cd692bb25746254c25abce30924aecc2d2c7e31523eec3cf0fba2572704c6051c0f0ed45294df9a7863012620c4f909da31026f8d3bf23ca37ba114c22911f9293612d8a4c9bdb208c6f682d5297e151a6f6c6630cce199416a917e9acb188c6b24d879bda361c8e94def84be0a226f6c66f0cea474a6f3cadb015d378e2dc8cb4816f1c2405b4dad9b5a1a1466c49078a1e241a6d6c68519ce0db466149b7936e36b26f0c3f90e5e1cd42a64ddd87b2266ca5c89a69bb70d7c5fd4dd589da300a6e0cbf506d62fea6dac5f12491366e6cd8c049b671bd4a3346858fa61a126d6c2c906b5366e2dc8c0c9b2f512c8154d8b94760a0a6c4c63d0a365bfc81546ed99d60d7c66b46e38dc61bb401a49c187ea27025f7c61f17dd361e16a94be9b03169c2d085cf1aff453c93891129afb1ce43fa4d7b859e59ca5f7ce4b1a8a346c66b8d270a0e2fba6aac3ef2ce531fe3ba8cb28d1b1a3465f4c4f9332379a622c9991ba92fc64cc8de097df12f4322436986d24b22422c76d10892fb66218505189d2fae51d83ac954b187c276932295072a9c1398aa51c02185c5418b958c7a2e52541caa7154a09cc31e8c0712322a0c0d98e132d3253ac408873707920fac5bb840f249a2194129951d0e8e34c45f58bef1c3e37745f68e0697df560465b4bed8776243a5f5cd7d2b02365a5f4c3831aad2f8e19f9144954b301c31e8aa517bf147c8154bdb8ff256741594bd786763c640bf82b097a3102c1c1926e973b07249ea4b9b83421da45ab4b43a5263382552cb43154a399a5b7cf9b1a5109ce0dc8273154e4b945b74b9396a61e5a42cd27503962164399913487330db49fd832b11ca0e649d84ad98e8e3822139ccf3180e09cc69883d9172509ce6888aa7037233cc603827315b22ac41e68459080e34b41b68ccc88b32e6c49e42739a5633cc13983b5217634c2139cd1103722a9c6038cf308b218544708b9104060ed41398ccd19c220c464f427387360f4c6d692ab294209ca22cc3b517a22e7485d8de301ce11625e8cd1117a2478c22c4bd18c2a2ad465b8bc19a12327a586cb290cc12b666038cf315b22c34a6e4ad999e62a9c0dc8615180e2dbc55a8ad929b92eae072862d2ed21d4cb4b494982820aba408c3cf0e6e384c48c87d112911c363b6870d26aa17bc9ea881710222eac0ad9614977f49041594bbd923206825d6d669255528261da8a0897570684b934b9b91ca4aaa53cc91901be2e6c93a48a9800a22a24b4c9691bf9238648c842f274e076440b972682e3257c53c400982e223840044ba587b218148594b9da176394a5cdc81103b109ce064872104e5050e0a1853a973324246984b978e721cc401a4b959f36176c8194b93a9ba34425c3c7571bf91f263e48160970b501c3b683f70de6509444d881103392e0688882d496ff18449558dc311da21044f794f086930d243d595ac821f1a2c087428da51244c41464ab7a512239455b4b7d8776062a5bccde92341))) (q (ReplayFast.packedGroup 6 0x59448aa8e6b046a02941be422184b639b474542118eca37b2059c99b21864412039c2251bd63e92020c63d03660844059819b11ba5b841e383eb081e01040078d8900e609e410880b32dc2003c02088dd033601cc1a29341266e18143ba8241207a3f740fd829319ba56046754073878e0fac2079635003a583c8d280730f1e57e48d340738e6a4b540348283075628ec039835a8423084446e42198ec61652108d6e10c7a0f1c5f48041266e003c6c486f52a3a09044cc8c2d221a2b2a059c8dd2dc20f1c1f5840f0c72010499b800f245a069c0bc80b32c6a084410c91f5246a029c13c8d81093e08845f84219adc2003c020821884f3384ca8e95330fb20bd436f8b1c84330f1c99b83eb081e48b4b1a8639034e05e410894e913a20862120ccc119660a3465f42198c0a556c3ba40b3adc20fac31c81a702f248b446e83c700824cdc007863d17d2362437a96450f2a5474059848d093a026c24840b389d21bd405941f59b2a23a2059c3eb0c72069c91683c729d20a0413e824d0a6e44ec10c859d0b52171c4a74069904e20bc19c4041801e5b841e38041021a583c03491a5023202cc35c91bd2c6d02ceb70800f00820434b07806902321de431e83c71cfa46944d98639016609e41a282410f160a248d3825f03ea198c3be42418ef239d4360824084f318f4b7083c7001e0104086960f234a39f4059806902321de44d986392cde03843a389f1048213a43c58289147601d42d185a90c8e266c89c826f0c0a31fc68d426f8c3e4b1a120c7790f2e39d439a86c30b4e3a24253411987d618e41e39177113a208c41488652c6a06743b291a703d237b2059c10d0c72146c938937d0d82268c73a8de10f2d01a6b708041021a0facb07966f078e103c8d280b300d209046c540b38082583cb70810d234a18f41e38be907d61efc4829233081e18e4b37800f023249d473496bb297e1df435c86c326fa169c2d180b30a5e2ea42d484e9129d04661e387bf0d8227c46f888230f4e1d9408ac6eb006902ce25584a712020932022ce6b050e07ac6274041adc20f1c02091970d7201141a291770f7e1df412f8ea4808b010435c9197001e5b841e3863d008a1e3405989f10efa199412f82850512012408a86ff2bf609141f581190942474491b85a2848b0f1c5bd4115adc20f1c1428245023102ce1e383ed2aba1d942a686eb29e60e3a022c3c70ef221943bb83ed1bde097c207943f0229010631e8e7f001e5b841e3863d10c2219405989f11cd209e4053826f1aae4b741c780410f16127414392450b4501061e38d57014e1e5c39a87370366102c31c81a705e245440208283008a0eac25187f1062909e631e81b3001e2184b70886504f2165e3c5811884f35b841f5800f10c218f41e38d57071e02cc971943f0c0a09e43ba40b3adc2003c4308865078e18f431b83ed2aba22743b487650a9a0e3c411819d2a6607a43cb82870a3602cc7188637036618640d385971b8921961e3877907da103c15b838f04be549a430d6e1078e18f46ab88651bde21843c587050e6a37b473481b32dc20f1c31e8d5710c20fac00e96bb240636026f6c3ed0a992196b70863d078e2fa46ab81150f4e39a40d983c70c720fac00e81a72d7605e443281df17d51e9e1f6876503661e9c2a64115878e1de428f863707da227408a96511bd909be13786c31ce937be1e3877907da103c15b82411ba527c64f886c123b537ae20589d09ba7097ca4747a7a9121e9a409c03f1025365e1f38f189b0f129c25585c72ad136066cb8f1a8fe3171c3f842b78ef24efc15b4d7d9112221430b93708a6b096c1e3853486730ce47324d5b991a4a7464146938d2657ba6a8c4490d76168a627c3ab028e28ea4d1d1e513453116916950502b92fc66468c8f051a3202565cd4519ae43e46a149a39bde1dda45acd5d1aa24d1c6ad44918c7205d451d88b4891f123c24893ce929f191c4cd899d2186239486789a3129e4d1caf38e20934735f45f88c452c7e313a4a7c60519ae4dcc6f58ac11ba522d61a585370b3921961268477229521861208acb050d204e12091a68f4f0784126430b8c6e268c89d96c0801f5b841e3863d14fe0c2c12d850b07d21a44b0c8e57036618e429b800f10c214848d78db71702167e0d3876b068114864828d80801f0f1c12d8e570a160fa429b86392c32003c29089051b02092429ad1231c1a0a12290c63907d236dc5c581a6801f0f1c12d850b07d214dc31c8a7f1d2224146c0859f103a51bc88793cb1cc20a1400781f486175b841e3863d1aae0c2c2e7853510ce384c2904535adc20f1c31e8d570616173c2e485a92dc229fc1bf8385071214d49a08211002a002ca9f840b02b914d605388b486175b841e3863d1aae0c2c48c96e1078e0e141c4853511ba380439b8e130be217bc92687d110ca167412f80350d861e3a384cce51a425a2c668453590263a62185d6e1078e18f46ab88dd2dc218f41c2830b0a6a06cc346c52f0de20f1c72b8a7f0c720fac00e8e231d42361a00ec01d001e59bc0ae466f8a5e1e5475186c3129d14d646e830b2dc21bc41c48385078e395c53f863d0cde1a3430c863907d614d43c78d870efa1c24ac545358e5e1cd4124819d0a6a21ac3d385fb075a097425b4d878f1e1df46c386651cc10c2eb70838511ba0f1c72b863d1d52) (q (ReplayFast.packedGroup 6 0x524a248c91d131d05761fc80d501a604940ae44178796378413e828903ce07a412e825f082d055e31c94ef245a1d1c0ab4475879a1fac442429399de18046578577052633ec2438cf9082211d2243c4b10c3e18046e58461133626744b988e5219e496c8e3911921ae033409c81510f66236c296429399de1804657829308eb33f4225c3e30df9102e2e489852c210ce63998982855b145457b429399de187c3008461133a23949f18c97079e0ab465782930c02187c230899d11ca4f8c64b8cf70eae266c89c8dfd01c2277c0ba8179021249d406f882913450ab670e8737198a153c5174293801e2ffc2378c9684fb37841434279a7be44b45524241877e0af458842358462367a0abc0e104dd046631f875712d102963108ac880eb32949498c9480e7180c5164071997a0d9c65640458c3e2d6201fc03f28a1003eb7080450c7a0f1c1f4840f04b6165c00796990f7e102c29a873517ad003e02285971c925b8431e83c707d2103c12d800f00ea01cc8c7807105fa0914a3080a50816455442b870f02fe241405d945906fa2be42ba87950b4613a42d486471822267459d86f480e718f40d996e1008a003c1e383e9081e165c724807500e624141c7825b0a6e18e408185350e6e1cbc25b8c11075a17ec08c824104f901ce1c783c7235e36dc3a3823510ae01ca03ac0450b2e5b841e383e9081e096c28596190a6e20441108157120a09e42cc96b51d1a02bc8d082ad00ea0a4c12487350f161e2496a85a31b0e1724433920d1f4a304c23a429387d2096c1e3828524ca0eb213cc3e90c721484124853482af0114b70850b078e58641f4825b24c6002c6f48e8c823318146cd8c0d1bf24dcc61394a51865041eb59926280e7516460886211baa191433b899d221630ca034c17b105a166a022c045001e043493c8f1a808b01ccb708597078e18f41f5840f008a0d141c2801d00d2171c08c8157020e583c5f78a0f090e112c51d82f282af5b841f5863d008a01c42cb83c7081e0d14039800f00d20464701849d0c0a3044310827905e237540ab4279801e5b842cb83eb008a01cc03481191822188431c81a70c7a01c41a281791c06007424e8605048a28ec6ea81e702af191473c899d275e308a08cc6391fa63784718821080d35b841f58045068a18f41e3840f070a003c3028c4700d2146c617902a80d301a4b0796e1078e0fac2078045070a18f4038863902323f4a034c00f2dc2165c1e383eb081e01141c28c47068a18f4038849d0c0a055c617806882af0f1c31c8fd31bc20844a79851b0f2d01a660884911cf24f9c61087ff18390116b708597078e0fac207863900e614bc31e801d0cde171c13c817b1cfe1684507960f104e20bc034844b02ae46940ce804484f35b8433780730b2e171c346800f0c7218141e383eb081e380c297863d04f20e3c0d385a7052630442488dd50c42191452c899d219e0ce2337c00f2dc201cc30285971c0618f43378c470d8e45dc60886210c86266c4ce90c3219e367c19c46c7801e18f4b70859700e619bc6238605078e0fac2078e03071e169c60886210922190c421899d219e1d8c19c466f878e0fac20786390a5e29fc2e4866f1d4e1d1442f86c68cdf172436e851b0cdd1d16753916110be167237acc311885167e606937317f9128e86784a2867330846119347183509e600e819b2c1e0ce2039c63d0366003cb7085970c0a0f1c1f5840f0c7a167c1a286390dea366c03987451c02384ca9985f105ea1f6458e8c110922210c9f487470ff209e4a8e85df0d7a16723a2c00f2dc2165c30283c707d6103c31e859f00e20d1424e86f51b3601cc5fa8c110c42190c4ce90cf0eea124442193e90e8e1fe43bb86df2066126c3c9902b0e1e06743a2887912d51dde3ca878f05e240cc92a8fa489230f7c24847758bbe40ca37ad6e115a6003c1f5807318222fe400784d917e5167e054800f1bf23d3a24ed341093901ce31e81b32dc2165c53f86f5001e366c31e83ed0c6e3f4c1088735078e557453f9177071e07a4143859f113a2fd481985df0b261ba44ef89b300e51bd6b7085970c7a169e31b8fd304221cd40f082870dd645dc1e3955d10261e9a2cfc63722ee2da22cbc00f0c7a147c620902a894f37dc81544a3a5a22d5224fc6011c9d1276916951f188912461f18c1c891b1d545094339941e5a5403a96a917d50a4e89d96f2847702a46fc851f18823da2038c3c717d101065438bf2801f0a4cb708041078e0fa4348823b11ba096c007833909220e3c19d800f2dc20104348823b11ba0f1c1f4829304b60ce431e8491071e1234070837d0ed605fc0ce8e6b2bfe02ec8d0833f0f2e01d403884e90b4616a49b244918d220fa412d83c7231e0914178817f2b464552246c691081746bc3b583e904b60f1c19c8e7f033a50fc1c74293adc2010411d88dd0d220fa412d800f078e18e414980e1033614d439a8d89067206740bf86df08920df43ca820f28da13a41c785a305e216a45e4915486733c64a30838e85270fa48d7859f1b6d08ee31e81b32dc20f1c020869107061efc12d83e90c7a14dc46e800f0c7208ec081819b0a6a1cdc39784b7075a17ec120861904fb36d42d385c71afd08ee1e38691235e36dc11d82350b2e4ffa052c0a506fa5ab4a94422184b6446c11042418706096c1e387ab2d52) (ReplayFast.packedGroup 6 0x28de1e487e1260e53ac5698385074e55ea19cc10501523d3a17dc6f307121e5c599833910e5007600e8a2f017e11a4b44877505f6297c739477589da02fc00e8a2f00b211a43ba800f0c7a036c51b8a330a363bd251bd723017e0074517805908d21dd400785c68eeb191c4cd90cb03521dd4b9185908eeb3304b4486210b8e53ac6588cb5167e32aa2e3c5c70c8d11a62768a2f08d216dc00e8a5f202916de65885bd197911a62768469017e0164517801d0b6e003c06d8a372e4611a22dbc647133a23944cd90cb0c7a06a481985df1c065c8c8ba8a7088d302fc02c8a2f0c8e267447284691c06169a234c63d0ee90bee68685b71a4d0166517801d00b2003c23482fa83d704245cb8289050e097c51d81eb00692a3e9f18dae950734342128d2680b3007402c80be8dbf1b7c3ca4a71a7c6353a517c4ed145e003c00e860101b628dc3108645133a23942d38a5f8c02112a51bcee51467031c0678c1885f7036c300863d0ef2147c84a8ef505f618843228a5f0ea6031c60f42fb85f628dc5194a5faa12266a17dc2fb1bc928de3ab80c91b9d28ce60c8d0918a128be00e80bf00b2278628a902a8b270f8c62d4591998245d463940598352016217dc5c31b410166300805905f3266c15bc61f13b9016686190cb00b245d46cf8c7280b3316c65d940b1981007627680bf14fe18dc23f863d00b2177c30082b70a3642340d989e100390ade31e85df017e06a415b903280b3164405f863d00b206ca15bc61f2db219144cd90cb0b2645d46f14059856e18dc1f6889d10463f4c360847f14fe0f2428a8058856f18dc1f6889d10463f4c36082b70422056c51242b78c6e0fb444e88231fa61b0423f8a7f0792016615b91e50cca1c2cb9b87f5075a0be417d82f500b1164e63791751979164622b801c82df14142838c0a803b13b405f86371fa61d1c23f8a7f0c02007430f86451336267489c88e504de06a4007816f1b35007605f9177291218dc1f6889d0ff23f4c3a3847f14fe0f2431e8647133626744cf913911ca22dc00e81a9001e147c3c597372aba1ec41ae884f181a09bc0b7c0e70b4d00760c7863707da22742bb8fe9211a06a42c98591003a277c7c9907d2c1e1adc0ac816f026a3da2516c3e3151d241e4838bec9427180451b497187ba25c2495d3ef12551f1e1c387c684df13b413743078e6a383a17bc30705ed19b63368b9a8fe70e143f94a0f8c3e279a358c3fd0d6127c61eb8d6693ab0f3c4ea4811a9d620424a7c00f150521e612d8ee6867b0fbc19e483f876a391a382c3c31a910c6e1d9831a83470ed40d144998e0a12623dcc3d71bb100de2d5803681470f0c051418d87a606322a7c3d507ae354a20bc3d507b20f5c6af4157a16e4a4a05fc94f02ae02fc198c4f319fd032e4b080ca817f02fc90c40cb879a237408585f1110a1ccc0ad8547240102fe4a780bf104e055a05fc54f129e21e405f8411130a32cc68c950b1a3502fe2a7894f10f202fc30f89851966346468b8d1b076e542442540bf8a9e253c43c81570c3e32cc68c86051bea2a1468b83d5076e212c52d89231a1e01a466e836701062c149438a71127a1ecc41f87b90f7a23946648417193654c485482550e2e24bc06580bf058605440df88d52692228c198482789f6300a2a7c94f02ae153c20885cf196637d468d8d9f08161bc44fa8d0f11b6209a2a7c94f0a9d26161ea83d91bbd25ae30283b514e1153e30f815709f221e42748cb31a2e34541ea8605076a153c68d876314c6210c87f8c9b0b720db439b8d0f277a33222a7c63d07f225842a7854d0b72198c3998a191a1d25a66c6893c929f13b40ab4901a63e325a20bc15d082d23761e6810b110d236e3f08e8f260e21ac40e815a90f321940ab454f882245dc1fc89610a9a1ccc23a8dad071a153c8288a250bbd21962768cee90c34f8c6544827ac863322409d3e31b791fc638e96828853496c9db80cd01821c543918b60884f10a42138b6082af055c90c47a78c3e12223cfc71d08191dde12e825f096d15161e593af0a8a128a3a2d5330a8d1bf630085e987c239422a2c1dd072114de8678a3c809b03541438f17009914865ac931f0e4e17a49414491997a32b430287ff27cd11861ea8d1b280632a20abc1570a410a4e6488045197d055e14981570a6e15dc37e860114be330465f861f096253246c884610eb21d744cd899d12e62394867879f21525a0ca7881390e46151424846fd87aa180430f8a37159e351237acc91126232fa29bc4110a6d1b1e65f868d92ee32ea337c35d094514de2bb8537197a121c65f459b982211bc65442db87aa561a0abc15705260b6c6598d1b0c0a28ca16dc15705260b6c300859b0c3e11842e3c99d11ca169e9f18c908b37180451b85979b5632a216dc3cf0c02055c149861f08c2266c4ce89a711ca22f42cb87370a6e33041da90a920d20f646c8840301761fe41ae828904a624bc16d831d1956544465645978c02187c230899b218614dc65d92db198114de300861f1c0d055e0ab85218c3e1484149452d9b5a5a12290ce09196506960d289a684fb49d4411882901be0fe420883cf02ba09f455a8b97110a0adc30b870b24c252fc17c828a82af180430f8461133644e40ab89a7117a10441498e07195a058465e427d82ba0fe44b0827d1c261a8c2a6449d8192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x324caf38c9c94c3188c5308acf93ba35144ce90cf263e08fc6544a618c462984564c4ed154b1804538caf50c89298652f8577194e329452b83e90c460f0c3d3959721963254ae086db2d2610641bb8c9294bf0fa4311825b2c9e266c4ee4a1b8ed6567a1a3c20526ae0d4c0b18a1b068d29661f78c48905f0fa45148a590ed620bc1ad82b302c6286a52cd17d1452083c104838e945f145437882ad1666515236fc76b0dbd223e300888f145e18842828d7094770acc519c1290f2928b613182b0944b03ec07f8026938743fc3878afa91d70dec92548b5841e07aa411d64f0742442a2b2c3f70c6e4d3c3b7854d113a208c3b8825b079e15945cb8ba12cc915961fb94a707ee096c2b28951217a03540f48de6911f50146364883916a266a40ec5050e424b4a11ec23d0f29090e1e4956707d2096c709885713aa1cdc40e924d04862b22414d4a7287e1ce48749461021203fc5c6481d8e6e50fa3d3c3c30c02220a3a2c4330ae11c16b2795de8dd3096c7358bd68d1b1d5c4e145df87b607ecb61457d8c4208c4447430b8c6e0fb444e8829104615f42f88fd322ee11fc53f83c904225574065815b143e0e3c35186950f2e1454098824d0bbe0c2a323d3e3019e55ca16ec3c10e4e4f8c06788e311d253b4497891105b901162e780448bcb0f0c8f0925b029202ec188964905111786276973a8b8f18dc2e38fd28b7b23ac832459b8fc23a3c9838385146e056c379881d10d902fe1f196bc803b007405f8cb28a43143c832941711ca34644ce847f1c3e191a05fc0bf001e0074601846f19350a4e1e08a5a808b208402240bf803a32cc2908293003a02fc2cd85fd0c0616f40d485e10bfa179427c875712fe35b42be96de8b7b39742be8e5e8b370a4c00e80bf0b3606a4632459b87c237d4728452185260074659860507c61d8c6fa88ae8a370dfc72b882110de0ebca4e4487878a0ddc54b4293803a32cc05f8605035202fc00e8293090e346c31b8fd3042231942cd87331a310a4e00e829319651246248887c852702fc0d4848705260f0405f801d1a3618dc7e9821118ca180c8ba94a90b35124638782ac8527007465980bf003a0a4c30281a90a3602fc00e84910526346c31b83ed1fa61d943b4821122ee2274290859b1ad635343a28ace8b3717a427484f30f2e1ba467f45218cce1ccc0ce8dc6852706a41494491803a32cc05f801d090e124428dca7f1a35124605f81a9090e02fc00e84910a2a146c6b68d4d0c6e3f4c10887351449146e28a8487017e00748ba8d1b11e218dc7e98211219e1ba496887968923180c24883310bd112463018d6d1a9a16f431b8fd30422187c3219177159e07a461d4487817e06a400e829389b231920fac5071ba901161bf8b82803b13b400e804503ea0a4c0648cbf0c021482149c1f5008a124400e8931184507d60228491001e3242022c01d092201140fa8293268a342469e429383ea003c65395e1194507d60fa8931181d07d60078bf6808b00742488045001e0a4a022c68d003a124424380bf14fe166c02285a9001e18f406d8a331dea146c378846f0c02374430f80e703e91a3600e8491090e02fc53f8999008b003c52f8c55008a30622cdc0bf090e124453f800f0c7a036cb918a331df63bd42e7851a890f1244007801d017e15dc34686390b36039c2438c171262314a243c487181d166e2cd861f13ba3f4c4cd87471169166e516859a8d1b45c4248c7050d1a124400e80bf03521e9a4f0c61f226227723d3cd591aba0f0c3d34705817e1c1453f868d092200740d4860113c228be733864493c318044ce90cf17be28ba382c68d0922007405f81a90e0922d689c826e8e0b15dc63686fd1ae61c7430f87d68dfb121c638468d803a124437e868c8b8f2b3c108449193c202fc00e84910b8e1c12346ccbf0c02188c322899d219e1a32382c7050352316a382ca7f198218043118645133a266c86583e527ce57043fc8163116a16a47398db50e0a32fa45ac6230c8a267453f8cbf2066172473b83c5070a2b4c1d392ca8eeb0f9c1bf8e57074649f22e3c0bf0922180445a8a7f0b8e112c3ba45c78b52063c31186451336432c2e38590916b02fc2488a6114fe5c8c3bac1a918e516de8658590892302fc2488a710c0212442f485b68b8f18841f193e70c8a35943fc899b01c2432c52c95c1229e5b52248c0bf0eea00745528a3b0352316c2e38647133a23942488cc10c6e3f4c10885a71622515a2e3c5c7167e22d22e3c6371fa6084456785c6967f12446604a3b954a191c4ce88e5017e1dd400e8a612e4628ec0d48c730c6e3f4c1088b1128ae2cee9f18c58962304bc8154a3b94c25c8c323899d219e28ec31b8fd304222b3c0d48af798e24c7c62c4acf878e1cd4aae838f03c21bac565c287159304bc3cb4a3b8c8e26748678601035228ea552c647133a433c47280bf003a2a9465f85c7276e496c9d784c91e2e403a552c1a9068a45dc323899d219e266c861860114c2367c51d4a6194c2191a538c1a90b7922d6323899d219e06a445a4a3b9aea35dc88c8d6089230f9424845bd98de16f463147758eea40aa517cd7712ee35c221bc2511e2e10da3bac63d0a3113fe3f781552b6111a64bb8ca685f7328c98f8d3c80b31c743908ca6803b02fc517805908d25a243ba85a9003a13a427f82fb0672) (q (ReplayFast.packedGroup 6 0x33741db86210aee3774a5d93f70c8a4edc43d84e909e61c3c3458cff0b821bc44c487911376272c3a387291696197a25fc82700e505be0ae8605008a33bc0b78487942e34520b7c15d1a32121c64d816f1a1e05740228cef07b21884051958682df057400e804519de181468c84311a2e20841db86210a5e17249c58c6502de19142798cff0de224b43808cc8890f00740ae8d190c0a011467784311a2e12fc687963f090d12fe00e825b07de05740228cef0a5e17249c58c652c9e597c640893b03860dac243d0e5199110c61db83d90c4210c43e1884b127a430c86789472e1110661ec83d71ad9102e1d983b11b4d055e0ab808282df266c25f89a68117015c045415fa4320116022815d1a2a05bc53f815f1a3505be0ae840b001e326c601816f1a3618dc68b80451a2a1814290440b808a37d40ae840b193605bc302801d035231943118d1b0c6e345c0228d1507d219141b9899f1a3222dc8bb847f174e3374687889d06ba259c2dc87f91992214c1c186d71901102e0ae816f0c0a00740d48c650c46346c02283c71bea19144ce910b0aca34620b7c15d008a34540afc62102be003c601866b1935057e0d480450c0a0574632940b1a2901160b7815d008a31940d48826808b05740b7882702ba00740b7815f1a2e18142798cff0a1633241f483bb1c92346c02282ad19ba1c3cacb88e313c60624af393b70292343c4468d1882bf18140ae801d1c92346c0b784e909e6057c67f85b91a1e102c68c86171169102e1f2862102ba2a142bb833719ba4aa497a87ff218e472c078816516550cde542831904a2207c6644251a1f2278c86595c108321b6a0afc3e502be4e5a0b7c16f003a142c724815d0c0a346c6648621077619144ce88e5219e2df4af390050176343c20585c91a324edc86b851b0e1e0b7c66e912307be55f464d416f82de003c00e8e4902ba094431081f484a3057468d416f803a39241f4815d0352346c3108c651a2e0f940b786051aca22bc9f383c90c8a03843a387ff2ace266c4ce82b3056a337486588e5066e098c1a2882f1992579c68741f599364da4601416f82ba31941f286231a32181400e864527ce26743ff90cf19ba4d1c664899d13360ddcb4984871ad505760ae81f514e2057431e816f0a3e003c5fb80db018e3bd20b7c01d1c920574007861f13ba267447293e30c3e27744ce895f11ca266c5fb8ca90df24a244ca8c93194e45f464e415d89da28b40b7801d07ea0404ab7817902ea058c0d4922d11b6057430f89dd133a269c47288bd08d24d6c3ba825127c6058464a42518b86325a0aec01d02de0fd4080922d035255bc0b1817502f228b446d841104b605741fa81012ade05e4916926321e24c0c3b781a91b5a0e3412848db8c02236c514861f13ba26744728469142e170c6544a2d82de00741fa81012ade05e40ba81a9245a4fbc0b1860111b628a45168a718c3e2b22516c601192a32a41da83d30cee18846c889dd0e8e26744d382b5117a094c6d1831d115528a612d91430212498c157874721e207e4a648cd715fa33aa46dc60119fa336430f867713ba1d1c4ce914311ca4f8c64b454d87a619ca128c54d209e1a4c0f0813104a1234e37885cf11b5223e0f18250816f02dc51684b6910704244ea416f82de486237ec3b32d960e6c323416f8c7a06cc0b7801d1106392463686fd0b86316237ec883003a15940b7801d110629fc7248c6d0a0a31bc2bb86fc910705bc63986211106003c5f98c590a0e4da2441c16f18e6007451488d3110605bc62c816f18da18842da488398da141463986210c02220cb44850b18ce31745208644910731b46398c6f111e266c861929318be16940708753110528a60b78c730c42180400e84ed11a6090c5388c5891a700740b784ed18e6188463886010c8a2d644ce823f18b105be0b7917085f733dc69d816119c905be0b788d3243229fc00e8df50c6e188c3008a290c8a0bec4ce89a122ee3f4c23f8ba711ca27143a3876f0eea11a46f68af5070611d438787810dae16d463a4af58b6a2a9664a8c9312ce327217dc6010c8a267486782fa94c32d646464a29803a37d41e3825b2d5a1dbc6f68b111cd5234e00e8e4902dd22d636f93430e5a28a23bad3e3194911a69f18ca282df05bc90c437d9a7a5a0c67b416f8eea188c300837d001e05bc3228469133a34fc6088ca912be1c84a1844698eea0df430086230c8a266c861930111a6302a1bec62308d234fca02899d11ca218400e862308d234fca02899d219e23944cd91390a0a18044bb8d4506fa33ac1ee8d6501c246bc8888db7235e1b1412d83c707d210ac5cb80bb16fa335ca1f954c86fb096c1e383e90b4a038407f84b109c60eb46cb8747059e22d41be446994c2266c00e899d11ca0fa4b27825b21864f8c9808ca285f70bec552846894c3188c3008df50c891dd690c877522e1297e4af942e8eeb00741f48a610a161dd4408840b07925a345bb81f10152297c66b8ca91a4e5d5c6474acf829e3cea52fc3e90a162cfc6498c9d192a0eecae195e68eeb00743118acf003a188c52f8ac907d2188c65383c30f4e565c3ba8c9494c3188c530824315f6277457a8ca895f7090c57d8b3f89da188c5524afb87ca0f24ab383e90c46180465284ed13ba4f9c4cd899d0ffe432cb2788e5192a0eac1318377105e) (ReplayFast.packedGroup 6 0x6360c684fd138e33ec59c8c0e938f26e43f844fd99ee302c69e8ce507b2256c4d280c71b8632ec65194c71b320d7c12d870f137a33420c6c18d09fa06ac69b44fd89fa06344e381ab19c5271e4f8897713de22f44e3871d298e02ec49881c3055206ac65094f9223e32e24e3c9c713e306ac67a49c79c32271a27ec18d035634ca0c6c4fd03191fc6af08bfe89fb27c427e89f10fe228ce6978a2d945a35123f8c60d0fe233946758cd90e3a0f946c147f18fe234c469f941d11de25da516d54719d11fc6aa38cf30fe234aa4f8cc6d18c231cc63889b98e3a0f645e544fd937213f46728ceb19b233a438e83e5179513f627e8d3d1a8a595c67d44fd8c1a0f744f88cfd09fa34fa4f8c9f114234c04884897693e3183467b83b71262154426c94bb194602ec65d94c306f926e64dc83e513e2339466c8ce9198658ec98049f18c5e27c45088d330fe233d24f8ccfb19aa27c41da835f21fd284650887f1198a2dccb2047f18c1a0edca5d87f0942333dc6688e9506be16b24f8c7531a79275e6998d37187233d24dcccfd1a7e35144f886ed17a506366898d151a3233bc68d8cdd18ca18440c683c307b218bcaa38c9b14da52ec3b08d1119665a0ca788d170e1e1ec44dc8cc912a24f8405d8c8106ca54c24dcd63f06be16b468749b7936e277a3e1c6e7070e07948d8405393be30fc0948127024a1e5c07c869d0d3e05540294671a4ea1f0c41b45dfa57e177a048d32d0bea206c1bf969923860fb43b4876d0eca38bc72b89d71422282c33883a328ee4d7404889b9145302742ec4a2192c22374040c663010111d641281c902b611d2040c76901011fb6221844516c11c1e164848b0796146a031c81b287611ec36282c907e6018a13dd3bd0fda1c1c187827b22ad27de1308026891f123c0d949cb86f62a5a413c9611c22384c48c8bbd0bde209a4dbc1290f2d262648991b891fb015c47e497b81be49d4360863b07920faca8d8637177a29e48f2825f297e5cdc936834a8647249c19147a383b22d5a34ac0df0ed21d9493a87371c2617a450c87a30d2a1fd23e1c0df0eca4fbc93a83f90f461eac70983ad04ca51143e1495785fe255a370cba7079225849aa870d0eda4f542f7838f007a1b845198a1a92af1754435494785920fcc40d91c323360dec9ea87650ed2282c2ec8090925725843b69355173a17bc3998b530f1d22be1e493550bde22ba3e8c6f307021e543cb8b330e6605f443687d112ae27da3f9c3cd0fc24c1c1bd82c90e661cb4abd817d1669055eb0885d502ad123eb4696890a161f841c287f3146e1a9437988750bb2123c6dc431d87960fc41bd82c925ee572418794bf297a0bdc0be831c91b723dc4fd959a916b0de486948af92c22e743998888913756140e4488d8e8e10a426f484b87f225244ef482f87f2096ca53810121ca277c52782ae904f1f4444c876900691a5635186951595121e24384de808f072c39a86e70f2e515c0978046903f1db45c291c329951f6e3b681bc816b02d413287c3a8a6277a3c8c5db1df51ca6a5f81c88853111422184288e03058c4e0465f8f62185c32b44bf891612fa31bc3cb0fc24c1c48c8731176517a6709896124ea037c360810a8b870fdca53825b07962c0497080fb02124e74583449b893614622e0ce131c02258408585ef0ed23f4a2b1c4ed0bd10d2612d83c707da1db433f889b12560d24526448585920fcc1bc84848a430b243f682910629146e86788e529f5122e0ee848a897f0f2ca10825d07e60b24a5f8291062a1f6c3f78b1d03921da4a1d429182aa054c14880f913bd122e1e5942104ba0fcc16494bf03d2079c0e48291287626dc4ef4485a59e042c415820b090905d616483f12ce609741e594bf02e9121e22284430a5210a21aac70f1c7d0d4e1c38186863b2c642b14003870208145b280031dce25ecb04426ba60e1f84abd41a5840a2f6cb5c418783ba392c0c3831282eb0dec3f094bd2b9205f4148848a82df12c43a98a212209057e2d4853082bb51840bf41578a621ccc396817c812321cc1aa83530de61b74a3b40458a2a177200ec60502ba0074048935b1a2e055c68a804519de45dc66e81a52155055e00e8e490123057468d8091001e326c6018045174a33ba048c15d1a360244302815d1a2a011450b8cee812318140ae8d1b012200740ab815f09d213cc67f86f10b9e0ab436f8b330e66056c4c187d110d5057e00e815d1a36055c04888111936011437b8cee82af057468b804519de0ed40af815719b9057e00e8acd02bd02460ae804519de346425f815d008a33bc302848702ba09ac6878175193600740b78cdd008a33bc68c83b70c0a0f6431080a3012205e40c681c32e122254632831d0e8e4484334426b82ba011467786051a3210c468b85c90a5e05d464d801d02de33741ec862102f2430cb8488950ff21d1c0c68c650c725a5433e816303f22e2c57e8833199106361ec8179076e52ec193826b276d05e649d958682eb05740228cef0c0a34642188d1702de337431081751a1e007412d815d008a33bc051963f031a33246408e8f045a26f4104819c82eb05740228cef0c0a34642188d170b9214bc00e825b04ce05bc28d8c6507ea18e408086692ade0abc3a3817502f22e2c5a5810921e2332228dc15d008a33bc3028d190862345c29e877f02de))) (q (ReplayFast.packedGroup 6 0x59445bc823880d301a46a28d3d1a3206bc60781ad175631c2034cd3d1a3206bc607860f00d2329c02c9065077e191c471839b035a432ca218c7080d334640d78c0f0a120fb40348cbf027206360d68c708273038c06388cf27b501a61e38c0f22561d1c6b48d190d22096c0d6833f18e201a467440b791d2258ca1740698962563c31680e5257100be0c680691a3234f467d8d37005e2e446a080b7181e064409c895b197d04e68728cd525560db4a3440b79a7a34640c889b9076a34645c88d411a7a02dc31684ef07ae101449d8941219644e44e2819714d6038464693030dae50ca017ccfb027226e469e8cfb1a3200bc0c8cca700b21bf2017cd3d1a3202dc67d8139076a33a41e98ab31a3212c4277862d005e35041b38161146225c43dc893b12820334060816502d2432c89c89c5114e065c4aa80e126061d1c26f87850d9e1b54223402f87ee063c674863326b64d4444e8d2f03021dbc0d0816d12e23e4c017835d06ca144c0988c8d1a164ad421b413999d20f4c68c94dd181d02de5438cbe80d3063427e83b700d234cc68989d713de22f41548cb909de51246048b6b18d604044988ca126061d1c812406989fa063403480b71a2a04e45c88d1710420f5c0c883d7150a0edc3088ae919920b241e590e519660aa449d893d1282385c86588e52596146c4868d0f03120d741bc81cd04da320468886d70c5208cc0ca819700ae06ee09a88d68273208466e83d30272064664d86112e5d04e61db8611032221f438781391b2632ca09cc61119ba0edc09c8d1701062ba4145893c82730fdc319935b113a34443fc941d12e2382c478835d2e26332205bc18d09fa01a40dd8139016e0df2339c3d51b39150e1b68caa86fb06ac0dfc93118b102de5c880b706fa34ec65d8c6d07aa06fc66884c18f7a0db40d141bf87aa0b24383893d037d0df61db933113de22f4154832e816f2e441f98633076e06ac6368c6f2662278c4f790e5227222f462e841b2c7e315c633820510f229ac30980fb016e18942fd852f18d104e630683d7027219cc6ce8ca282730f5c5c8860d076e150c5518d3b15d2334416481bf127624f486588e5219e06240c5837d25421304690826d1a5618a44b98195032e04e40b588d6837f0f2c1db840308360d7464492cf03ba0b820ddc18d09fa01a40df854d0ada33941e9860d037632ec3808d3b05f60d9c49e89712dae34ac1368d208e032d3c306837d29e21c3c3d88d8f1c3233441db95e327c236622b6c931194506ee67281bb1a760bec574893d0a8a33420ddc3f70c664d6c9a8889d1a561dbca0e8971034206ec0f08d98837f18341db933113da27bc45d88bd055206440df832f8356316a0dfc1ab18be0f4caf1958706ca46cc62c8c5707960774a459154832327bc45e8b6a80d30edc0348d15180606fc5c88d170e0232cc15483d5127624f486590cf2542343c0c88c65065e2e4468b87070ad906460719429032234440b1882d11651c0603481bf1a2a300c1978b911a2e43942b6caa1199106fe0348d15180606fc197428b8a8a33220dfcd15180615b4632828b291232cc1db8cdd07a6101449e90cf11ca49d43fc86110312062c9db90d7029202ec06180bd0e1e1c6c38887b10e02504c664893f02961edc0df47019966513c640428b85160cbea0b8c9a851715b463283f9076e33741e98405127a433c472893b124618cc12d86110312062c9db90d70176030c05e870f0e361c443c38d1706ce4a845e38d0f199209b41e5940d294e344414582bb1006079c380832e8f0f052454284111a22037c93a876f08aa068456f8cc902961edc3f6901c8adb0edc66e83d3174501a60348c0b134a328c2b68ce5172234ec3f890e519a257b4955456d8ada31b43c387f192b632ea3c3c3d3134a328c0638dc3298e36641af870f144633422b6c3d30ada364c65d456d95d64d42034c3b7266227b44f788bb117a0aa42b6878700d24aac5fc4787876e4cc44f688bb0f0e4f8c5fb4787876e4cc44f6860b91764aaa034cb910a860edc99889ef117a27b445d89e3227218343058bf3181a106c8728bf5031237e453580690c4a2a9a305c25b076e4cc44f788bd2582101c3a3965d176a1ac22b6c3b7266227b445d871d0c1a360c1e992ab17f9150e1eb867289fb33d46778cf72bc22ffc4e38cef0c1a0f0c4bb89ed117606244f589c512c6278c38e81490c5a12c427792eb12e6108c291854319e2184c2b685d30ba233e43c38cec831b063469c8cfd1a3634fc6a289772bc227bc60888bd03562dac639418d831a13f43058d1919f634dc1ec83b529ba303cb658ca70fe226e60d58c708fe30f643178a6d197e4cbc59b460b8c1656e43f88cee8c17182c67a8cef12ee24c44f18c971372271e0d58c609373430c997933d195d182e1ec89b91a261844b978c9b0c1620860d58c648c170edc3178a6d19664cbc49d8b6a89fb063468a8cf71a660f6427e94dd181513f627e854d835631b227ecd3d1262328c67b83d909fa34ac3058cd10a9a34ec404c7fd1361182e1ec8aa32c764f7499d880903fe24ec86595c10db605ac30544fd9a7a24c465184fd21ca136465d454d87960edc4e594b689fb15dc5518d3d0632334474a825104da34ec47888212b82058c459418d831a345468c8cef2b72346a0c6c18d19fa33ac69f854d1a89) (q (ReplayFast.packedGroup 6 0x3394865817d07de0e041a341459a76597c672966305f504460d5802f079e2ac40008cef1a36319431583b52cbe1d4c87f8cdd06ce0d7c68b8203199102c667c94dd1819026e12d820705565954084408f879e1ce45d0405d872629641c8403997120742006c25b07de35ea003c42519e1000601783cf0c2a22243988887011e00049cd93a7000e003441e870f0d3600bc30a8039086a3a7435285d70dc629f43bc809b09061d5c80c90351d2e01747d44039805e080c30a803914fa175c0584039805e080c054883d0ca614743718f4f201e40cc2389036801b06c430a93a7085e0f3c9cd820311121cc4443869b04b60fd4b3983f504b618d45c68103033612dc2fd814505aa14ec0be820f0b9a168c3619112800f18541e7939b1112221c34d81ab000e00e421a8e9d164610f4289800d022100e60038615085e10dc0ed85d703aa00e20edc3cf2736080c058412799e2053c66240b18672140481540078c2a4e9c21783cf2736080c4448731110e1a6c12d95690162001c34d85d70dc600e424c8e9f024e1b2c1594007800e075609584ce800f0f3c9cd80a91112001c23e822881630f3c30a88870f62194c289813102521694058806f03a31b0c8a782b28163336c6768d011c0a331a000c02f011e000204dccaf222e3302027cd4306e2323a01cc4ad0d7a129200accaf197a0dc463b4001802a000401c80b1009d01569168272809f32bc66083d907a100e60d883f10c6a0f3c30a88890e62221c34d825b21ca59cc78c87f5045e0b3c5cb81030336074410784b70562156402a84930d721b0c53e83570a3a0e4c04d84a8800300541e786151112221c34d8267007214b416b917d03b60a04807804f0ad255a474e86a5164610f422b88811d363eb477280290722086c00081d48503181c140900308b63d3c2a490330ca640ac28484c52e322ffa140c0b100e1076e6788c051bae5372058c7790eae40f201cc1b10c6a0f3c30a88890e62221c34d825b07ea59cc0118b97171a040c48284b70bf605144e082d52a6a45f417a95492ad200e453e85cb200640ac28086968073194c28e8d51089212a200ac3cf0c2a22244438015007213bc81540398d361934289920d086a1ddc02a40158162077c01c83cf0c2a22242238393043600540898267201e40ac2678501024a04ac1408f1b1d3623f47d6401583be00e41c983cf0c2a222438786530c9a144c09881290ef200541058583195e32f46608cb10daa19e200ac3cf11121cc44438b970f4a1ddc25b833b002a160c8b0806f1961015e6578543197900e60d583cf0c2a2224443869b04ce0b5c8be8473060a0c0c7a78fad00720fec089900f03b6240c46284372056133c280812502563c6c74d8057011111ce34d84472ad215a43528880888f10dc114c11304ce403c801902b099e140411444378ca6144c0988779201e3a6c81e903308e61a020efc3cf0c2a2224443869b04b60fbc87285a5004659cc07d80ff025204945cb87f5059e114c141820f004e47f415881df092629a2058c52d088e06ac1e786151112221c34d917d01620fee02795691d3a2c8c21e851304ba0446099800b022102c61e78615110e22248be81ab088e0fec21b845b05ea59cc0588477099f403c77284c5205511de32985130262001e0039032886f0f3c30a8437111101c60388cae888f14b412d83cf0c2a222439888870d3645f40859569088e10da22ed0471dd213148274437a01e10dc801444784b60e4418190f1041204940958477056510de0898267086e40ac28084c51dca08a6092812b05023c6c74d8fad00ae08a221bc6530a2604c4819869708e63a6a1e8ccaf032753745fc408f805e0f3c30a88890e62221c34d834d075218cc0c98203273610bc0d080a92ad2226436286b90d8620f48078fdd20823d3c81b901d0d0e11c422e808f20661f34801437d995e32b46558e051969064e30a8ab503620f3c443834d07a20ea455880d1032614b41be839120062a1c6a3437d879e18544448731069a0ea4443810b21e20774092812b08ee1074364858283271ec46578cbd195a0ed40b08367127a28c448f80bb050607341758cab0606400a09cc0cf27c623a4034c963099d00be0348d131a6e00bc4988ca0805f01a4a248c09005e06a46358d371a2634cc09c8a111a7104e60348d371a66344c4bb871d298e02ec4f1802f06fa512460481a918d604e489c90cb00d25124604802f035231ac1e38d371a261834699825b1cf639ac070873b096213bc316876f09c225cc0c993370b0a34a21bed449181206a46358d330e3a531c05d912302732a1c65c4069805e01a409c837d1a2a326c38f81af275a300a1bec02f02721d041be8068873724c46544191818e06421c7cc9503f631d21bec56d0e3a06bc06d8eff2bc206460678bf6827301a40d7819102720a2e0d68c648273300c68a81391a360a84aa28cb28273063c6018139160632ca0c8c1af03220a2c03441e983d207841c7428b98164a2447190cb051606b4636428b98160a2c69f82a128be32ea145c18f027208e68ba8cba846706b45f94195835a04e4639419180d206bc0ca819100d206bcaf08a8717f1064603481af032206560d695e117e5064603482a1031e06bc03481392bc2304209cc69104b60fa41e3912b1ad229343b78771067e1eac01a8e6b1bd2) (ReplayFast.packedGroup 6 0x34dc30683b7036a04040de87db0e8e34e4315806721fe3b9c7374305851604e469a8cf513aa02ec14088e311ca432c49e830518d64fbc0808d390b4a52640e14305876a0c140418ce2860b169449580e10db634e217ac9311a6d0a2e67a8ca1027206d49f781011a720f64145949928050a2e69a922d1a524f8ca9292d884fb39241458d28827334d467a8cb907aa06d409c8ca104fa34dc30683b700ce0bd469c84c10607333c1e587631b3e18ac17dd0ff0cde27d2033cd3519ea338ca4c8067160a1ef466742f59a6a33d41db84c1199e1c1c1e582c9097e122c49e8d1f08064c2c1ae954a84fb33d469a81b50272328434a8d39076a1cdc65c827d199e1d8c6cf862b21fe27d41ae8e6f11ca1204350427d99ea2c84b264139997236ac67a40679a6a33d41db8ce30106151449e40418c1e0f541b68bcd2c9a28c45dc893b019a030486590c3001100be6d293e2800300bc0008d331a2601041e480672d12512468f8c0904fa32e41f4961903525a345698c6b19c6333caf383dd0fc6238c694862d0272432c9ad8ca1032e03845c0427da89230240d48d33150e31aa033c00100ce01040d48001005e01046898c6b1a6a0f246998a8719720fa409c8ca104b609f469c90c91b0a03848d785a5221e4444671842b152224dc1428ccf13a2553213ec5651a5209f4671828b978a2644667917d1a3d09f6348825b07921694092833f1b2e39ac3d1404180020104033d449181101060008cf51a2634cc0178067079e0a2c0da860f076a12c4277827d1a720f64020427d879e4e6c31d927501be4cb413e8a791a3e205c6718ccf23ca58bc70242bb929259ca145c00119ea34cc1da828b217634e2145c0011a2634cc0178067051613bc67a8d35079e49d406f8ab50d82185c68f827d199e02a41b6832b029e3da415d812f149a268a13ec3f901be49d4a998adb04fa2922145c0010369019e0008cf51a66328453a8d12808318ac96d875314da27d49518cb911ca03840de83f520d2444405d842a800300bc00082fb05ea010468a8cbb00ce34fc307934b0e1e06b40d78c6d1816517c0638a5f11e101060d782fb05ea019c0208cb31a36300caa2828a80830bec17a80670ef206bc17d82f500ce06b408680411cc6039c593404180822fe217ac98b26961a6c1e48615035e0fa412d86912ce6008c0d682f5171a2de42cc96b52d763a3217dc1af01b60754167cc032b66326a0eac1af055501a65438cbc800300bc00080691a2a33dc65181d5059e080c5c88cd119ca0bae1e98830859f328c68a86151a760b3c65d83d508f2500c387836d11120f3466842cf99460ecc68a8ab126a20f343b7877119a211a4bae836d0c1e23a44b1824718da06ac605942f07321c3c50c8d2083ab01a467b8d3f07b2328cb658d1480d301a40ea8cef195e342464b41d580d207546598c9b059e0b5660180db2b650b3e1ba8820856332d46558cad0fc632da0eac06914ea32444ad8bf7150e06ac62c406980d233bc64b81398e42183c09c406980d2080c0ea8c9b1992102c1588c03018a595c68d8b9107ee49cc66e91bb0ff20f4c1af8aff03620ffc0b1894121ee277a158c203199206ac63296571a362e449ad83f724e633745028d1083ab0754155c0db03223b92141cc95171e327a0eac1ab00d229d462c8a272cae24ec65490cb17224d6c64a941d193d01a603481d51936113c68d42818c1e41a20ead65714ea32a2068c3d92d9501a65589351079a1d1c3b7877100d2345c664836d080e24f44a088e5138a579c6878a1900f61c3c39f869d0f0613a427a97610ba233fa034c3f724e64d443b78ab1079a0e9403484ef01a207540d58a7518b1075630a819101b606c477a86531df60754774838d2d5645dc765827308aa15fc77841d59b5a21340e48b531df903460c781b101a204461c986b1200501a665287750e4223a430780cf00d10346277852d205604a47734001805e04440ea800119ee322465d83d501a2080c97787df19a2348409ac36b076258f41ff4009ab821b6c9ee813501de1ffc00440d1991233dc69d837119760f541da83ff1276430c0688d9f1a7d03466448d3b197618cc0688b6919ca0e44aa84229835631ba0edc1ab18e50756088802f079e18540008cf703aa080c3ee92ef0fbe3344444842f0f62348439886e503b5077ea2f88f5225e58ca0edd5e71c0a239c672897d02fa0e0443985a90b9a154c2928d2a83ab345467b8cbb12b6302c2a68d3b03aa136469f41d58c1e33dc1e78615110e1ec40688ce506ce2ad4636834d075228741da88e5123e41a405d90f1050633440e682ea800304440178001196633bc1da81d52176346a0eaccef07aa0ed4202893b2196185455a917518c9051626c8cae8223044401783cf0c2a051468a8cf71816075469d92ef0fbe2224690870f0c0e031c05b92aa83ab0f3c5588d3f07b2096c6e1836d06ce334452c8ce483a31ffc3e44111805e0f3c30a88870f62096c088814519ee32240e8820327363344690836b05da1c2415d8d5483a30f3c5588d3f035631b43178cf7076a0f94644825b1a7601741b881d7038643fc0ef85751276412486584dd032d051601783cf1562000467796571a35044601783cf0c2a222439888870d361ec40d58ab1022233dc69f8c6d0c5e0514101939b19a23484af38e0511c6)))) (q (q (ReplayFast.packedGroup 6 0x75c69c862f042a087c25891750ec623c44bf88e5219e2df4120c4c728f9087e635862f0f621f1468f85c909621d8c228897f0ff213ac43586f11a090856635862f19c60af41de8d29290a507440691e111e24b9c47290cf11560b945be947d04a64aba0ebd69919c632e41f68a7f0f3a52140c08c872a5e5b120c3c3bd05ae183469a818719c60af41b18bc51a52171c69c96292bbd061e69a87bd077a183454d8319030e34e45d88250830f183454d91771a5218a4258917501ea23c447a88e5219e24cc8978b7d28fa14a429580cd0182131c39187150fda1382075ccb900ce000405f83c71a26380470187371c2617f468f87b101d60fac0d4840f18120d7408b80c7199e02a45be83bb029e0bb447382bd1242338c17796990f7e07349b88c87050e37a4aaa82151ce2087c79e40eb98d603ac66785c129d60d1469c8d3504b2338a075ce031a3e3694af340bf80ce344c0008ca1017e061c66782f5022e30242858d35153645f40d483451a3e31ac6718607019e4f8c1ee827d11c623a44768d392196430c4b1862f0ffe570436d889709624f940b2816901d61d643ae84d70a4e109c26641879a26061c17a8ca0830f32841dc800100ce02fc68983c92ace0d740c393ef035234e4604819101b6183c9f188e911ce24444b1892103ae1efc67182bd07be16f4a17870f04d25cdc3d8932683af0b5c6508c8703e21bea0c3c0bf00ce0f24ab382d707d232840c39617190e07c40e796891a3e1aac567418798d602fc03380011942344c0d98d3507720b5c1f480cf27c6238c47488e71176432c86189111242061c67186e11c4e0af469c862f0db61ffc1cf80e122ba225a0c3c3c92ace0ee445787bf1a72321c36d81cf01c22c6c12982750e1e5cdc9a187b10c2e4e3c99a40bf80ce02fc6358187199e045c0eb4187994232e412a8d130772061c12041d7835230220c3cca11972095405f8c6b00ce06a4604818719c60af41ed8d130772183c2de418780ce0f241dc81871a2502fe6508cb904aa019c68980bf03ae333c1c28ad3074e033c9f183bf11d2244454082419a6e1c9c32341d787c209540eb82dd1a6d075e1f082552d12075c68f824119c502fe6508d1305ea34d465c80671a26000405f8ccf22fa045c68f8c09068a338c4c88d29061634e412cc7ff08a102fe65c83e10772075c6718363178a0af469482591a721ffc31780bf13ea23c449288970db60a5c196425999720f8418594db1811075e1dc83c904aa061e3df8c87039e04e606794f727c5019e689800119ea019c09c818719c60bac408881f04b634dc69c81d718d60fd43158259199e463c1e5811728c230240bf81bc84b3075c63583b707a60d7c19541d7876e18341338a9b29765a0ca78870f0e2a02b4667895101761542056c3b7051e0d7c70c81d7127607e48658327127e1b6c056880b04b20c02175c18719c604e40338cf51a260004650830327de34e41758ccf05ea4c1c8be870f1a3e033c9f188e911da258c258862b27ca13442928d0511a634a2181cca1030e338c0338cf51a26000463583031a720d1c69b8339199e4c1c08d917d0e1e1ccc39685f10bde347c06793e311c623a48658963096257042688163290a34144c185cf0b410d1e1d9971c8673061c67a8ca11a260bac6714303830e338c09c80671a2600044228d29283a3fac47841878272019c67a8d1300024c7469c818707b2000c64383031022439469b8ccf076e18ac1b5832ba1fe370c3a381bd18110c0e98e8d3907b25b2c65041878002019c09c931d1a720fbc67a8c6b030e204412d8d3721ca0edc667965f2c9e321c49d836b2725061e635800100ce33d46898ca1060634dc3f98187199d0c0e1eb8bce830f328467a8c6b0272019c689800107ae4c7469c93e311c6432cae086db02c60384a01835d06d65824643413980ce33d46898001197204e469b83b7030e0cac67181b719420ce469c83031642386219ccce30672011c6674339882234a431284b101be1d1c1ea835f0672302471e896507fd0ce62088d290c4a072c39a86e724ea1fe406f8747136e1e5c156816309d234144c9844114ba24a2195c60d19ea546c69c81b719420cac667831d0f625bda195ccf52a3634e41ea828bac76367a0dbc60d0ce5061e67a83b70c1a32e463581b719c60a2c650832b199e061c69c862f28025a0ca78870f0f624f84a7c833921fe24ecaf9833b852a0c9a0c3c117181232e48ba88f12196239449d83390de607741c39577108e061ca0785030fce28a219cccf507aa53e41ff432b99c60d7c63583b706370f549da428b99c631ac8ba80f511ee0c6a0dbcc6b0c1a32e40db84d91a7106de8e1917710364cb43a387690eca34a430d84b122ea25fc47884eb1266341429286f112ae347a09cc06719ea344c00081b50656338c0db813904aa0f54145432b99ea281c69c832b29d61cdc6258ccf1a3e579c47188ed227206e41568d0509621d8c31593e509d61494271953d1a510cae1ea87f31942333c182c2550517183c06781fd280506de65094eb1896384c6678a011a3d04e66678a8b260d019e09c8cf51a6a000468980671812045c667836d036e4fbc69c83d91b8506de0008d1300ce06da09cccf51a6a344c00080671812045c66783b119720f541b683ff127a2394231406799ea04e4145825b060a) (q (ReplayFast.packedGroup 6 0x31d41b896d70c12327449d893d04da430c96c8c9e83af045c0d58c590a2e18540eb82031072324c64f8215193a174c0ab8531140a325210ace2d195206ac62c862f0a4a579c47693e483af18540d58c591c5a32a428b8ca503ae327c31884530caa32742e58c99042310940ef81fd89d6419a0efcd4b0aba1e5a0ebc7fd179a431c64981b781c204e20abc5d302ae15ba08bc0d1022d05a650d83ef040a4d84773876707560e9401e835a822f38b408b89311a89045e71693e311c6432c0d58c7307ae145c30a862d032e038409c8cd7022e350c41c8d31283a33ac0fb8bd9191d04e61e6888711121fac3ec817f02b61e5435f82b2822f06ac71681d718e503261d28320802301940008011022e326c6778cb3019200ba08bc0c9022e32bc64880d11981045e064811719fa2ffcb3d8c96822f045c0b48191019209540db8139019218540fe82032cf6077c61641fdacf6350c230847906da1c3c89b8cd6836f09541ea8c0f0c2a183c23c94030e1e07f444483cd17f504e6ac08d44819303246778c9b1966300c1ea8255027206dc63280df0e8e26320dbc3b304aa038c0db893b05b506de58f953707e6337209cccef1936300c68c861512c203140d880df165a1d1c2df83cd01ce2b4410a8cc906da345a064c0c9027232bc64889a517f104e60648139192e4d145ff41398192045e0db81688193032464b8caf04222ffa064c117197e32445fc861512c20ecc06485a711d2183c4b181b101be2cb43b485bf079a50bc655870f143232d410a83991979045e1ea81b101be1d1c3b48765032216fc0b48255022e104413982150272303a10ac85916cd05a60c88bad17ed045e08b8169181e08469f181dfa15a12720b4c61511b9045e1ea8117093a039c4c488cc827312c407384f10c4a246a08bcc0d17f60db4a0140bf8ed22a22017ca631a350046032802f0021019e2a5908c80af3274b1f8c930c5e1834aa38525192a0dec579896d1932109483384bb2a0e25cc471925a805f06ac0178cef193632cc46f8c64805f00bc4988c90805f015c64b802f18c1015e0db8d9318b1004603281ab00ca000402b806719f6329c65f8d1918e20f5c05f80111a8902fe28b8b9119d211e4a01870f06ca53fc646406780ce045c64d8cb3017e319208bc203022e318462c8c5b18ba105c18241178c2a20e41018517022e32bc64885a7195632dc1eb88e32196507465687d117b231da08bc203022e335c0088c92822f04e430a88390406145c08b86f30fa21e5c387847902d22e3c64a411787620f8408b8c7506d64ed208bc3e10609019e10186151722196c570883900ce33bc6328cc919ba2e3c688406780ce318462c8c5b18be31741e9830480cf0ac408b806719e233640e9c7e319e5045e6618cc7199a12c407a84eb0331019e1f083050505015e032800100ae34646778c9b1966153c63283b300ce02fe0088d1a80cf345c677806719ba0d9c9da4057817e015c08b8cfb194e074c63841178c2a045c0ef8211195e074c648421182720f34444870f08f2136465441df998a324c0e9c3d72d95015e05f8057022f318462c8dab18b5015e16b8517022e015c1f081d3192e033c12a860f03f9074e1b68305194904e60178c96822f045c0ef83e1042229dc64b8cfd077209549f18647027218bc47188bb0e1e1c9438c81d3073e432c86189130f260b0415f86db0e8e03bc074829b112e22c435a866084230f841d8846107fe18bc49d90cb0db6038487f90030e8e08f45dd4117822e077e65782471921045e1f08117192e295c65480411949045e1dd8255280604e40e78c7c817f045c05f8ca7197e00bc63840bf80ce077c6308c6f18be0d9c05f41df80ce258430a851703be23743b48a8d0839077e6628c931b5a091a08bc11719f6329c6388d4103af0db4123411785ae145c0338dad017e0b5c6d6811707ba075c67c94031949075e08b83dd05ae2f144b381d708a62a94a018cf083af33cca018c9e822f33641eb811682d333cc64f8479196d045e66c9403192902fe6308c590aaa316a033c9610a2e18540c28825105607240ad8b9280cb00046898067017e0f1c03283e904b603ac69b860d02d2302408b8d352d32586494480c711d2258ca17870f030f448c29a846c822f045c667860d223227b445d928882d306a46358165054234e20b2ce49069103ae12d83e9078e1cdc4ea82431c26559c29a82452ca2493458d8bd080cb019c6898cb901d634dc03281a916e23022032cd1301d634dc65c8067000202fc6358065181205940ef8d3882cb302408b8ccf197231ac071860d078e55741ae84b10c5a45d427888f111ea23cc4bf90cf126644bc45b874709c24cdc5ab8d290ff215e40b281d71a6905963de947d10a21c3c9844065997231ac1f08d1301d634dc3068067000202fc1e38a9b030e333c10a8ce302ca34d41c28aed15a634e41d383a9078618bc25891750ec603d422888f111ea25fc47290cf225e13ac0c581890bca139c06680c102d201920b2cc6b199e08546718a9b042234e497a87ff13ea27ec86388e5219e23dc07795c102ca4a7446b421198d6085467183c72aba0d741c18c8722ea0f0c0fd88f111e62394493818b0176515c10f8211266d087e6718d29290a587a10ac3c706ee38ac69c84a30829061e65c8c6b07c218341e381872d32) (ReplayFast.packedGroup 6 0x174c2eb87b11a3a59f46814247a5ca26e2114cb310e8e53fc38782290c1a08f66ff9682845353fc397873516621bcc97281a319d2055c66a835f05b234bc2e6824903ef114c4358a011a49068e37992e5070205f4439886d0b5217342e987b11a5e3494292827f19aa08b43ea8a3480af002428b94ff0e5e1cd43878b310de64b9402b8137076e007c0ab81db02d31cbc39a80bf039606840ce8c5f18ba46cc93982bd074e4454afa8c66826f35140e58c7080af002428b94ff0e5e1cd43878b310de6015c1db801f02ae04dc6608cad195602fc0d082bd06be06749399115074e57d465a4137876e045c376813682af1bcc1c3822d2462503a09bc3d70e1e253208bc72f0e6a1c3c31980bf0342474c0ce8111874e1834258862d22ea23c4867893310fe148c3d887ae803f18345c8838102fa21b443987b10b5217342e985d710fe34c46938a83003d015e97281571a89002628b92e500ae044400489b90452016c1b881ab18ad016e1ec81c3129a28c449e870f0176131c9d7805b072648f48434009822e002426c8cbc801318341ec8ae9001200546558a310176016a004c62f0ec20edc306940102d221ec19287b1029200241ae83710d621a2463d4009876e05a492d80bb0c1a2ba41ec800900b6299a08bccbf1a822acc64683710011044608b822925ca045c4dc832f25ca0f54088813701760a0451888ed06e2013c1b389ef18ae31ec25f8d5a826f0f54088945700b60dc4027836718ae31ec93a80df0eca072202dc3cb09820edcb6b894d034628c4201870f0f66033449e828911ca151412983250632016a08bd2e503ee04dc6a1823d0176045a11ecc8b076e0f5c28b823d0796515c123836519ce06141f982c90e51091e18d8cbc847b0edc30686b10726334c1ff845d1db63fdc49e923d098e23948678f9f28fa0b9c192421f855225a48154137a5ca07dc1eb813701760a0451888e317ba005209bc3b7022204dc2a2893d0106106c63d4137a8ae0f2c18c82c9026e013c0c283f30e5104de3068ae9076e0f5cb6b894d034628c4304870f0f66033449e828911ca094c192805b915604dc163805b02a107de1eb8cbf1a8232341b881d7876a4ed202bc05703ae08a497281d713720edc30683d90982087c05d8281298e28c4476870f06ba27bc43d87b1178607da10fd2e503ae26e41ec84c103ee0856a7282030e1e0d744a6420383ba43c47258d79110107de0d58c5c83af0f6497280410c1a0edc0eb8cbd280205a443d887d24b60c9438780bb29ca334c0ff963b05be24ec99d892f21960a5436d41d78c1a075c05d828111c6239447690c3127a27bc52893dc83af18bc3b0860d15d2075c6568cab06f20b241e581dd05c2392a0ebc60d15d20edca00816910f621f49ef83250f621c3c0a494e5199620248688ccc808332fc6a08ab300820ed466a83cb03ba00241ae836719d20b241868149064a05a61ec94968013183c1ec8a31019a03040e18bb91276432c86195430011055e9728cbf02ae063c31992e5197e145c25891750c5a03d447888f511ca44bc0b48d0b09d625fc72a84e10e8e110418387931a5e06de397854682d34b9428b809d16a204cc69295e719aa43c46d9825d2775015e02b81b70356145c62d83d502d2075a0dbc05707ae06dc0eb4117822e32f20ebc60d0a2e40ac6c18ee50e1e130c06a81390f2e403c3758438836f0f5c02b851702d3183481584c71b05015e9728cbf1a8a35044dc805702af02ec08bcda50501015e97283b507aa45d4865893b07fe0d9c1b68ce919aa06140e394e4802301940008011022e326c02b82d482731444974411780ae0aaa033c067127659340418bfb0fd22ff2033d0cb21864f7447d87ff040a2ff202bce2d0a2e06ac02b8cef1936346c632841900ce045c68c81570c62173432a85f10271055e7168d1b035631941d984191a22551c66e83ef02f21844b49964f06ba0dec12981a31772332416f892e822f015c64d806719de38b40d5841918ca145c30a8203199220e468881171a1e174c0ab8531140a337208bc2031992326c1d987e32bce337447281f7127a4bfc64040679c5a346c0d58c650c5e33bc20c8d1700ce34643b08cdd1012344431881171a1e14bc2e28139a81205e208bd3df2dae10844f1406799de38b468d8d17076606ac63285170c2a019c688863108a6195468785cb022e238c49d95e7010646146648cdd06e21fa464041179a2e432c86195c10db623ec99d93dd02c603843a387ff0f261e5466e87330d7e05a437f40678ffa2f3486381b71991015e02b8c9700ce03264988cfa80cf38b467e81ab18c218bc28b861500ce20e49f18cf311c623b4865941d19b2055ca488cf080cf18540d58c611c5a33f428b8cf927c6238c47390cb218625f436d80e1027233140338cf30c62114c32a8cf10b52172c0a787c10aae33b2033c62f07ca1ff45e28b25112e3364678874707de1e4c15982b50e5a083c06440578356145c71681171952316430783b503ae329c10a8ca500ae18c42e6883908a617c464e940911c6278c92d832521ae541c0334057994e145c64f80570ba6087c30986550bea28ba10fcc9f19321104275907d007300e42264057835631647168ca92a8e325428b8c9d2c7e324c1bd969313c64edc86b87b100ad085631783d915d21d846498c950fd2))) (q (ReplayFast.packedGroup 6 0x439435840b787b2096cb2f80571b5a182449d88231279015e10a8bd5137900fe6a18c7307ae130466b83cb007e442ca7e893d009e182200acd451a8231c400a83d9076a597c9978c8d12760dc42014041952a303201fcd4319d6442c53940159a8a35040e88ce880130194000801125ca00246778cb31a32005460180e700ae319405b8d17007e543c68d403fa5ca34641db8cb3039649d45c887350ff233740208c81027200fa020c2991276010205bc6351966300c0738cef055224ec49e90c32272433c6cf93df1a36343c06f8b510e8e33fc1368da904e5015e65992e51b26346202ac6e70e6a1e5a020c3d5013d00569728d191966364c410400980ca00040088009002a4b9467d8bff09e22b746574015938e00540a28cfc803723946c693af24b63c5c2649066802b271c9728cfb0786145c6578015017e006c088813e803753fc08b8b30802b18cc9728cfb195e33e400a8c7d22ea23c4472925b0176006c66c839116d2554200dc6330a2e0fcc0c2889f038e209441587650f2e1a4c01a401599f218cc9728cfb0786145c30684b10c5a45d407a88f1219e005466c801b19da13ac4bf8e5503321d1c6798307036e1e4a00dc63302722d443878cf10f7621fa00ac6330a2e0fcc0c2889f038e20944158765022a1e5a004c06500020044004801507b2064c00a8ac125ca543c6074015803600549728041198232fc63b8bf917220edc65683d300a901064da801b002a4b9402b83b716e20102038c6250b2901569558365240901061ea8c1117e62fd45c8927501be2ff43fc874706ca07ec1ff893b1226248ca23401b802a4b94379804107b2006c65f8bf90c56031c95594c711c61c3c86193170f1d006e0388041002a2b041ec92e5181e2fcc30680b709d2144460084b10c561d8c6cf92a313ea27e44fe80e1219e44bc45e84df0036110402a8bfc816f4b9460794ff0e1e4edca8489e280e3010400a86f325ca063c31784d9197e2fe4306804d09d214440868cb10962534407288f51e4a194c8978f2308ca1382026d4ff16621c3c3a3823c8083005497289b5008201c46608cbf18b600fc1db8511009901c600a89b500824b9402b83b7036201342748adc807f1bcc5c881cb29121cd40f08287007e0932026c60d29fe2cc400f870f0e6a055c0e58c2d018e02da020c6f318222fcc5c881cb29121cd40f094ff02720a1c1268de90259007e37994ff16661c3c39a801e80370edc43e887b2bc61c3c3d893e11bb5005600d83d9008201c400a804c80e304dc3068ac1076e0f646068bf506e2385c4d48c050b5a09ca020c01b07b24b940208169197e32f45fc80c70982370ca638cab06aa01c20b4c3d9026e5374041c3b707b230345f984c117f60f2c0ee93af13ea24f496c8083038609cc5fe835d245a0b241998202826f4b9402b404187b218bc0208cbf197a2fe43068ae90ec232ac65683cb03ba0b241bc830f0f6253c471489e28083010430683b711965004606911927be21f443d8bfb180a1c3c3d88ae4803704dc00d8cbd18ee2fe422c841a80374b9409b801b00ae256c1ea8c11181a2fcc5fa927501be106c3fc8747098224ec49e8bfb1226248c3838b1517f9006e1eb81931b260f5c6078d451a823234071863306e245d447a90cb122e24ec1ff839711720a7c6748747003504de9728137197e32f45fc860d076e031c95594c711ca23b4387893d13de020c88c8cad1c7e32aa09bc9b525ca0f5402b821f0a2253746088c0d17e6037c260878b0f1a2fec56b803f29c9015e4ad8c0e809b370c5fc400980ca000400892e50012015c09b804d065e145c10f89b8809b145c972862f009a05a465f8c77195a0d940ef4169a5ca05a40ed81fd991a0d94674404d8c5e145c972804d197e31dc0ef835d06d632ac1e589cb03fa27d4934879283bf0edc1ec89c31299013628b92e502d20d740ef81db059252f428b92e5191a07f415682110ba61f9c02684392ec108461568d0b042234920fec2c9297a0f2c397817d044a57d40fe4225859252f4397817d1c8a2a443c48357242a089443995350bae0d620fec2c903f9077e0eb81db8c1a5004b41870f0f261d1c20f933a83af32341b58cd482d30f640eb413780ae002428b81df0452076c97280bf027e1cd4397819d026e072c0d083b702d2315c62d8c5f0faa3a3c90083d506ca31a429183ff0c4a22f446c42299722076a0efc0570012145c0ef8259191e33ac1b28229076e0f5c0c7824684b308a405f813f0e6a1cbc0ce8259034232b420e92730c5a1e241d395f504d21f547479201196e148ca0e88f911b109a61c5960306f904fe05f87930f2e1d9437381a1006a49cc1d383a1075257d41428ea503ce1f54900813f0be20c444348a4284b302fc11483b702231c3c39a872f033a0684088927283bf08a41eb818f0a2e2e446608c8f04b20d741b58cd707960b24a5e81df0cea1cbc72282ad0e8e3434258862d09d625fa0efc17d03be174c5ae41df82fa0b245c881df0dba00d40fec7d524024bdcae4813e83bf21cc2eb8d0d03be2a0c0fe425997220edc123c3ff0b6e24ea114c3d725ca32fc6a28c8d17220ed467482b922e9015e004851729fe1bcc598870f0e8e015c1ec8229048e18341db968313c627a44f790c312fa22f444a88910806179c31387f906ba21cc43685a90b9a) (q (ReplayFast.packedGroup 6 0x4665e87fd196d00266a087fd1a5d001e032800100224b940048e2d04b600546778cfb19fa18340128bff00360064630863507ea031c94484b10c5613c447188e912e6430c89c89630a4650bc387800719b2007c3a39113056a533c3c786dd28d5007e1ef862b09be566c44b843f04e61fe42e6859c800f00945ff80c709e212c49728cfb0c1a4a244748963099a108ca17870f11c638b467e862b12e6148c46883f504b6000c63e80070a2233b4212808519e22b9c08e400780aa1e4c3cb876702fe1bc40be82d119da57d40034019802a33bc0128bff1c5a33f41f28019075e536a00cce2d002a33f41f2862f19de009400d8bff25ca33ec30684b109e20394a2188f111ea24cc89785232c6213843a3843f0a7e33b422f8019003d006e0128bff1c5a33f49728cfb19f24a2431588e311da430c4f7929521f2006c66c4025a5ca33ec3068e2d19fa145c0d58c61004a015401f8c7d008233640268cc500721d1c0bf8e8f015a33ca01cccd918c229547228ced1d1e13ac01c8cf2809b33648df804c80834b9467d8e2d19fa18340d58c61004a145c02a83e50c5e0fbc8728cc5096201043a3876702fe05f416895f519e2579c0a788e323c2430c4b98163112e148c2c38b5b0f5e33cc43388628083439466283ef22863914070881505a2065cafa88f12c8633c201fc51700aa06ac6308e2d19fa4b9467d86f316622ccc0bf8041198a00fc66c804d06ba27242e985cd03a633c2026c2bd05b24454679845319e100fe1f78205070205f4b30402599f2009466c92f5255227d42a28cc4804b096c1f787050037439466240159c5a4b94133877f002a2a1468c8d1b07b2184431581ff2dee360c49d868b21862cba00ac25b25ca005400d802507b200fc02680570c1a019c03f83f500b6463c1e5946102fe2efc3878d8280b7016c1c5900280ff2fcc62b84f12056144405394d318c5019e97283d900ae096c18c83ef21ca019ca6e8dc080cf18ac25883b70c1a0f6441e840321fe24ec49e87470eb21d748619139219e14fc15a930d2d0653c4070879b0e1e1c8c3c984e909c2370c5018c01135611044074057981e0ed495588e5127a0ffc0fe90e503ad013601283d904b6013430680570c56019c03f835f03620fd404194cf137a1d1c5fd88952a4a4aaa041c3b70c1a1c3c397887d038a27b43058bfa80ff0edcaf190ff127a1d1c8678a3d299d019e1ec8bfd018e4aaca6388e30e1e430c98b94ce80af096c001965d1dce019c5f9404d87b24b946078c7109e212c4315800319d2183c06392ab11c623a4861913912c650bc266870f299e04e43a38d0b2b36137c44b842504e610fc3fc85671a4900fe00d89b4804b096c71692e51822351430683b709e2009463980c7255623a447288d112c624f4a17803f19d60f4c026809f191d01363878e2d04b626f470c8cd6807f0fd47168003191e047c09180e100fe021491682af1a1a44f42eb851129c500967168c1125ca35141db83d729b5007e05d8273220218c42e682490b39006e00a825b0a2e06ac01f860d00360f6400f862b03be009462e90e500ae317c1b28c56804b077c1ec836b2c76315c55f8894803f145c026801f004a0d7402d83cb094624f40ff405b80b60d94354405b98f60dac66140258c5e077a00fc3b700aa0fbc012932f06ba278cb41870f0f261d1c0bf8e5902c62d6a00dc03f002a145c0d58e2d18e6007c647805b191e33ac1b2801b18e5016e31683d709620edc306805507de439466b836b00b61d9c0bf817d05a257d469380a92bce1f140a788e311ce23b48f08973124227bc0b1852305de21fc1ad8147039a1c3c1068109050d016e66b805514aa3914686881505a213acafa8d27150602a421a8a9880370f5c28b894d0c121c3c49e82ad0035007e0d58e2d18e60f5c1db851700aa007ca7f8b310e1e05fc02086ed129900fe00a851700aa06ac71692e51a8a31c401f805b19d207f4041809b0e8e05fc7478d2f015b236ca0e409b99d231c452a8e451a163a3c2758d2f007300e40c0816d08823e32041cce919aa0e2c16c8d2f0b9a114c69280a91ac6053c378855d1eaa3d4c685846b1ea1016e01f92e5076a06ac6388e2d1a8a43940eb8025a65e009201fd2e5035631c47168d450a2e01543798b311666068c0bf8ce9008233541af803e8083096c1e590f1013608b201fc2d91a5e17344c181f6802b005401f805b07b2010405880b717ea0dc44a68a3109821c3c05d895117f5010600a803f00b601041ec825b010602b405b8ce7018e370ca6386850e1e26f205bc3d90c564aac5bf8c2a815b0f6412d965d1dce019e3a380e1254d01063178067017e02b43b08040815b2a545fe406787b20edc306825b04ce597c0338c0d1556339c27880e5096252ec95194f12d061d6438780ad137a334a033d65f0c5e0edc12d8ae90ec2019c66194d1137a14dc478405b807e38b46a18c1125562394476893d13de058420d90f919d6323ca7e8cd6807f38b49728c0f1a8a35041ec8dc306ce0dc41b68ce9191a53f466a401584b638b497285170356005401f83d9016e31bc2608c5d00ae315c1b8805a816f4b9471681ab002a00fc1db860d0a2e18bc05b80bf072204346458ce72a8e52ec1b28551107e34b4b4184c9098e16b43529042821b1d8402d837118f502fe997893b0c12) (ReplayFast.packedGroup 6 0x747cd860507aa05a4698861d12d60d9c027810b19d505a64e987fd02d1048e0d78123032506be00e883d0b665b4c6d58d10824718840be40538c0a0f541da801d080a24f44a1896f2b5634445cc8d8d1a5d00beb92802f00a60f540c381af023e00743028d171a76048c69641af80a606b41da81870c0a051469d41ad830e0f343f0888512ea037a0c3c9f3013d014e02981868357141420941878c0a06540d5801d07aa34ac0c38d14832b007468c8d3d1a5e14141da819483572324154405380a6068e02383fd0c0a345c6a0861f09da19144ce80d78e0e1512051c5451339014e0c6861f07aa00741da8405127a20640a4860522d645b42d484e900a601446c680a31a1d014ea8d81cb24ea1f0c00e84550fca1b9c332863b07f2014cb869453169a099437381a30ab61a6406b41a38fca38dc1ae82f3080615c44a1843312de0d64322865d09da33fa0ccc173187d05f61ea811c805f05f40cc802f0309048e282861d1d5500be0cc802f0c420ed45368d3b0c420ed4536860502ea1f8400e8ce51a564a5c09189f5191223941a94199805e53ac6a194eb1426345a0cac61d14a5064e2cb8d1a831b32946d58d1682fb05f41ea801d1a36351469881878c3a02161da8605010a360c263916c830b0ed430283d517ce34fa07cc0f9026654ec0d3417d805e05f431083b507960f543b182fb063d05f65098d1882d300745098d10805f00bc0abcc9b142632a2017cdab005d051e4cc8cd6828b187c27c8a52827f1ff49f441398c7a45f409bc5db1f364232096c80d252e261c875412386ca021a039c5e127c500861ec8603004201cc2d585070245049694b90c30f4d048e1db861d080a5464206893b21861a2c4d88895100a1f2a08fc3f90c6d04763028b40822f52bc93e41159036470c43687650ed20bfa088c61102f22534b0e9530821b0af40fd941d02da569204cc099012a009a085c737137a097c1d497050e6e53940ee837901aa1a84a41917b0216082c45a40fba4c21df470987372a3a1e4c28a91d481cb0f3c1fc863b24ea2ef4398825f06960494144409f81360f3406f809f0ed219c2071c0fb26f5032e455892506d102fe7ee8213208100f63b6803d27aa1aec3648a3a81030fbcb08939b0e5a1ccc11783a502fa57d45c6404192c2020402040b7877e4cfa058c38507ce0b241e48b7704d502b627a84e4814f44cc450407b8bde069a01ec96127aa4d542f7803c8083258450c807b0e6601040ad409f8b76032a04dc961144247144158474810f0f64b4e40858c1e2822041c3f32cd901fe453808680e30fdc47085ef269e22743b78bbc80cf096c1fb83cf0b4a04948808e6b1e322e5c0ec820f0cfd01963a787490f69016e477941c809b12cc3a5871304ae1c0a020c1c9244500fe29285af14c900e61f28592804b1ef41de8bb0803f2034673401b8eaa100200cc625096213ac5b6400792c21a545de9274800300040328007004a4b940d6801b1c5a006468c8c650542346a00cc1ad00361a440d7803904b60fa41e392e5003206545f98c7118be183c063928911c623a48618963253e50bc637870f2c32061a00cd2e5078e06b471683e90d2206bc00f803f0542031c30792e5078e06b471683e90d2206bc00f83e50c5e096c00c80e529b6117c1dd8d0b19aa144436f9461033a091201fc2a1181d00e612d83e9078e1ba45bc8b1a803f096c6088d450c5a03941e1859529b61d1c1ee95a30dd233aa00dc1ad25ca006c6598c65035e300c00f8d1b28be23d447b891713f600e4b4c8cdd08a21fe44068d110b9a00fc1c48c8103f62b8a01fccdd180632cc4398b830de633fc0538c812a065b4201ccd1b07c2346468b92f525b20cdc66e401f803632cc0d68c65035e300c07183e1078e44ac6b497390e8e1fe41ae917511ea23cc48b8927003e337401c8385071233245628c808073006c1e38cb3035a31941f081af1806038c6b4973922561d1c8ba88f5122e007c66e92e51a3223c4472925b017644bc3b286331a2e00e46888ded0e6a07a41434039932236a46878b5119fd007e19f8253053d006e0d692e5035e00e4b4c801b003e316c5f98c7101ce0f0c3158218803f0f9401f860d003e18bc5fc927917fa1b6c25884510ec623d447c85ed0ff220348978523154e139c31885cd2609006e0d692e5003601341198c7318b60f0c8958a7f01ce1d1c0388aa680375a640d692e5007e010494488e32196006c2c8942914fe2a9a020d699035a2fe46088bfd22ea35a4b9c8a7f0f3a23cc3fc835d11fe0c8c5fa4039835e06b4972804100720f9401f83c309b2536c5fc4041835a0104026823316e2316a02bccad101a32da026d2e503190106972803f009a015c0208c0c80af4b94026928911c6432c8ba801a8083063c5fc8c1117fa49e402083e1225635a4b9c917507061d1c3fc835d11ea23cc5fa8917124e07ec964839d054501361a2804d00823032026c3c3031e4a2447190cb0b2244ac8bb8747154e18a45774041878618345fc8c1117f644ac3de84b10c5a45d43a388f112fe23948678241031500fe3168c0f197e52ac07188f111ea239448b93d708c652c41cb8cd502920d1467488b9162e323201ccc5b15822fca012c00700ca06bc06d82cf000e0754032401f8786536a00dccad2b1e2fe200cc4f1181d005665287fd193d))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb466040cba2ee251a061c011197a18140618cc1007204fc00e8cb6818700440178c5b0c0a38ac656801d196613b465b80bd82da3132046c2312e41013e302940a80770e0caae402fa4320046017803b002206a46574011807632ac04683eb00760044569804e81471d4c4cb404f8c7a2fe465d8cbd0a1e00746598cb70146180430e863f133a433c363851f027100460278011007632ac0c38bf9197e0f0c5db899d11ca4f5c65940118022013e0d4808c802300ec0468cab07d600746598bf91982141c1468cbf1982188431e936919225c14569804f0bb600441a28835213d02b61e0812081432fe49b58c90811b00ec0178cae8077032c0d4803b005e3312002c6050c3a143c32289a1138a1d442d988d1133644e44b780e70eae2e1c24a80a121f61e143c184e3015a02f40618005011a22a434185eb096a230c4dd89ab0e561ecc3fd82c50f41011e3028046819700ec5fd803b005e032c076894f0c763314302861d1fa61d1c204899b227238f4664410ba882097c55640ed80762fec01d80d7a6d6324a066c603027d032e01d814717f502fe22a90d92875018e4ce8d06808f143c356403b821600bc01d81a9008e181430f806307960074679817119de13b4320899d02ea061c06b8cfa80c7187c02381a90c0a325c00e8cf302e201cc67740478352181453b81130c3e104467980cb04ce047c67d83c3008e33dc03180bf215613e43ab8cd918fa266c4ce89a10fae0f6c0fd8913124623944e2871b0e220a7414d818903161e1407680f3073a00cc3688849066a201c4528489118d032e0d48c97035a33ec3468cf70396546c06f8cd90e8e49d41ed87c318fa07ecb61891511ca4f8c67740bf80c605a205ac1e52dc500ee08596e1016a253c30e800f155e0f141fc863d01be49d45f481750e8e1b043fc8455030e5ce455c8377240e094c01d8561181a303c5018bfd17ea0f0c9f983db03f6296c4cd899d01963f8c48988e50586111446b82a28077042cb7080b5001e2abc1e28175129e00bc01d81870b66033455b8d16807718f408596e1155e02d41e2800f02ea061c93a80df0d8218ecb9c837728b61d941fc8ab90eee0ca430c8605239a0d745f4894f0c3a190c4cf88b70a7a49d406f86c10c76516c0ba8765065220dc3cc83f915720eac3bf84550ff202fc81f901d20661adc2ee855b0abe115c18a8f4f201e079c01d819510a63a6c11386d8816b007455783c507f2037c93a86c115721c2c1a280b4832b26cc847419388d234520bed36d194505d61fc80df24ea4efc360825f157105c62d98cf882d352240ee83870496037c8cb87c6827f16cc09f4151901a274a090c62114b5028627d80e7024202820a2c4b10289042e30f810b0c0a00bc0d48cfd0ec6367c4fa89f913f644bc4b7801d19de33cc27684b10c7e05169bf857909bd0466673929d19bd043e94b8cd8821700bc302810b021e30446ea844a821f18144cc84091a36266c4ce80c711ca257c9bc89950e1e4ef4693410b821e042c608410f8c0a26642048d1b1ca63512085c10f0c420074553810b17fe300c60783eb0f4e430caa18ad31819042e08585b3019a0a3468b8aaf19dd042e3bf83e3003a181442189d30eb61d7c402810b19f62abc004410b8c421814321899d11ca4db4944810a821f0f8c310801d0c0a046468a8c0b1a56043c283936927ce328c40687fd19ca05d469d4119975e3104216410f9a2a3a1c605410b8c421814321899d219e210c1e18a2b10f6070408740cd8b6633ec5578d4080af16ac693402f80ae00bc6554057805e015c0858cd080af015c08c883d07aa00bcb928605076a187c533801d199233346d584ed09620adc2d98c93133626744b58695130223948678cd5031642a44d78279019a030442087b312e614ac0a8842911aa22fc451858e823b16cc3fe857c823300bcb928057003a0f546698cc9199a180430e811919a214147554119999a037c0e587471b560464649800719a9046630e8dab0f4e324c89c873500320ab4663410b8c0a0ed40a24057805e335c5098cc8805f00bc02b801d014632dc65993f3133626744cf89a72186239445b88bd00d6169c854816119820f2c0a48cad07f20b24383848b297e32fc9128315090a17a41ae87b118ee4ce465d40fd81fa5742051c5b3196d015e0178cbd003a0ed46598cb70c3a015c66083f9014632ec2da8489192218dc65f40a3830e32fc49881a31921015e65b861d076a18141ec80a3197614142da848927ce324465f817500ad028e65b86050146013c9f9864f133a015c47285a7079653ac4e58cbe81471f9c051917d197d028e30e89310f4e3244861831d252e32b204fccbf1976283c648404f996a16ac65b402fae4a013c017405389f2180408c404f80a6013c1ea809f0146042c30f811c82474f8c64f410b879a3a0c00e883d1f3606bc245825d0a41028e00e80a302fa18746888ce11a561414b94816081470074302883d07aa16a42d9921f1f363444670850502c22064755893d029205c204fc605032a037c3a3809f014618740be40a3803a34440d58d2a813f007441e83d50b66487c3cf8d1080a7013c00e861f02fa20f404f861f07fa16cc7cd81af1a5e344425f80a313b9013e41e8053009e45f400e8f9b030a181431083b513a629b43fe8d2a809f014c091883d2e0a) (q (ReplayFast.packedGroup 6 0x3c2c188402b8aee20d400f806080270b5c017802b00f215dc052808922fa040c00981098b665b4c04ccd1712623502009c0790aee187401580a505ae00bc08081a901124fbc0098199020640cc30282d7005e18f42d485dd0c8644c404c410387ea096c8c783cb02ba06f204cc51522fa36ec0c581890176052409984a1092e02643cb8b3304c21d0c05c87ef0bf217cc2b940138c3a15dc41a801f00c245f43028103213e16cc0b88d171a86350400987a6820720d431e85a90bba190c28a89a7213222f4276810880c318f42ed8f9b213d007e8d4801f1a8500b60168060814b0b5c017802b27de01e430e857707ea18f40dc83c50b120d14207883503c618145ca8c3d01da07440f3899d04b6463c122822105e2257c5c6817f0e1e06748aa810303362be48af80bb01b2012c09c93790952346c66e8d170b5202920f3c0db0aee20d430e81f503a206444ce8f0111ca46a43ba41e38c7a45f407585db1f36036c0f181911df5078e60181dfa6da326a0bbc7751a2d05868e38d18828f27dc93141099a2e33740b08cee81db13ec6ea40b5875602d4563405d99024f8c63a402b85ae00bc015858900ba022e08096e080bb0b5c017802b0b1201e430e857707ea18f40dc805d13be03b40308835011645f461f8c3d01ee096c1e581bd085626fc08441398aee18f409c408b8aee18f42ed8f9b16c501861bc960880bb18f416b802f005616240dc8113043601e430e8577033e00b4a2980890a7a45f403080df24ea20bc3b7877128b620dc39e87a90c0a022c25b86430bf640cc4ce855f0bba239422b809d0326017402c903a80c30184044408b8c3a16cc0b883b503c1018603c857705ae00bc015802d22fa0fd406685890c3a438c07b405d9e363a6c045900e805b0814773817706f205cc1308147004d00ae16b802f0c7a077c5f2802b13be49d40ef91f105ae00bc06f876f00f215dc0d78771281a0fd48a682af074a18f40dc8261011200b4148889a805b516c85888368057077c16b802f0c7a2f940ef80790c3a15dc16b802f07ea00ac03080ed1bea03dc12d83cb037a439487182af28c20174362910f242e28d4a95842b1522374c09790a105ee425c759904f20fa3da401690908273276c2ee8b6281ef18146fa8645133a239409c8193078603da0f0cd411a76122468b41398c0a37d4322899d11ca433c0c980f72662283c64d40f78c0a351450b8cfa811301e42bb8b9480c3077cb70402b83be01e42bb82d7005e18f48be85db1f3606e4791811322fa3e6c31e85db031e0a3c0768df5210204e4030812f0262146477d8eb708ae02ac0158089118203da0efc1a90c7a147c25341d5a52e2ff20dbc3cd04f6390a0d7c3ab0592212a0cac1911805051e0f195c7110103361d5894880f301e40d4863d129e00746038aa701b62d148be8b6f0f2101e616b802f2dc201e400e8d1127de33cc69884ed0c020f64a648747037a5b2c64f407980f2033400e860519e634b469784311a6103b608083f5227a19f41579111221e1b0c56340cd80f25b8416b802f003a20bc0d840bf9e46420426a908c80f30b5c01796e102020074688860519e634ac2828a75193e16940de882f19c21d1c33b8d30808b01e405f403b835e329a017c02f078a06dc30e80110c7a00ec1c28aed008a03b41a28ad30c0a0e9c0668d070c8607742d485b10fce21d437881c918c503364ce80cd259628b2058c6670cc620ea022c011018606dc017803b15da0f1402281d50c0a02c40ca8e41028e34fa0eac61d016228b41e181c30f4e1224865941d19c90726686954719b502c66368c73093e3192022d6890c0a0114b4c80b0808b077468385ab133601148618c6d2a2a31ca0d5cc6d0356316201dc02f068a00ea08cc6432b56487ca028d16819b4b2c638403b836e030c008803b03aa03341f08a2d0c06046429e81c92a8e05b454e8d42819b31bc62f8c7118e60f6c06641dd8376319a022c3e10c3a190c7e1899b02da430c672951519d500ee00881b70aee060401780c307da06b40ee803b2a5e074c302804507c2046429e81c902da3de462681fb1bf501162bb863d18de317c6328c570b6613b40fd8fed008a3fa20eec1b70aee030c00881d50c0a076c1f081190a7a07240b68fc3189a13e490f41db8c3a31b46388c6503af0f0c24441c994de339c67485b30c06017a08cc5771f3607243028fc3133a05b4867811919d107562bb81d3a2fa2e520e8c61d256e19143018d408393341c30e85771f36190c3018d248137026ca7587f313e6071e66c954719f9026e67c809b22fa33c20e2c601027d026e2ff8991027e336404d8cfc83873374aa38d1a8377337caa38d26836f007400880c30c0a31a42b18d108363344464f89311a5d06be1ba8d3c835b00448b840ad98b231c463380ad18e500ee1e2803a8357283c63841a38c02158a02fc3c30c464e5c7e186432262017a0cac4d91a89061e3b2803502eb1b9c3cb401b8e3e0f0400d41698da61fb20a3c9cb082904861db86030b56470208fc0cf0aa1017e02f81bb0311030e0618caa81db166c24740c3805e030c00880ed18b62bb4660811f196e551c1a28cac823f2bb46608623070a0f142cd8cbf0c062b4c1d392cb13ea23c44ce8939267503b662d801d196632dc3118cbb070a50144cd90cb283a32b41f382c924fa) (ReplayFast.packedGroup 6 0x286c00986f300161f9c18b917d0372043c30e8605003a4fbc1fa9453019a011406e82af056a01dc3a387670306054c18994df046e00d409995f509d21fe408d4079805a002c009917d0372043c30e860505ae00bc28593ef0fce0fd403d83ab074a057418881490281008600e82730c3a18143bf80ed0042021c0fb4061987a05fa02cc093040e01f2022c7e7074a02d418895f5279a04f4127402d85ae00bc00981b90352002c03c861d02020fd407b89df1bea00b41bd83872b220e949cd860501be19143a38208805b002c00987e7008a0c5c0dc801d05ae00bc08080f713be00b4a2980dd07ea06bc0ad86050c7606a403c861d0c7a37d4322899d11ca257c867819302860164975842300c215c40a993cd01f207fc0c14061820200b44ef87e707ea175428c8133012608341d28060808b0b5c01783f50026002c3f381b9020203dc4ef801d035e056c3a086050c7606a403c861d0c7a37d40228645133a23944af90cf0326050c02c937925d602ec21181610ae24e0cbb18153036e11ec0418291054a02e20dbc10107ea564407c953b02ba12a428c41618baa1464811415b879a06dc1d640f785ae00bc00981b90352002c03c861d02021f9c1fa80f7079a4ef430b89cf135a1cfc8a9869f0cd219f4a41838708fa0d04add938c827357644ce40878c8a266c86181fd014901e600e8d111a5633cc01bca75193d00c606d81e880170b5c01781b90016040c00993ef07ea187c01886690e8e1dac0f3803700f218141c38b350ff202fc0ac810e80f30b5c01783f50026002c01881b90cd21dac01b801d02020abc89e87470c3e040c28593ef0c0a043c03d815900f202fc1bd80870ff223aa05fc61f0272046a03cc63d0de21e342ec8079017d0566302801d0c86341c0288d0f1262327209cc99b21862b0c2768d1a823719144cd90c31586025e1078ca8810f0b5c01783f50026002c01881b90cd21dac0f38101055e4534436407ba4c654b40ce971b0ef500de1e6946102b64c1a018c2d7005e06e400581030062004c1c381011436079ca4181e504c60fd41d583a500f61d0c56a831102921a94379809704c2007430f93ef0c7a043c3e781592b9a14e48a087f9010e04cc2748515006e176403c8e92810f181400e863d013a04c42ec80790c8619644ce88e502c101ee6d8807b023500c616b802f002600740dc800b020600c4302861f0a164fbc087813906ba0dec04386431336269c86188bd080e02220f9c2630e8637cc900817f1c4a2b1a0cec6451336267486188e5014a07f402e41398372002c16b802f04c6004c00e81030062043c09c83a50756142c9f7810107ea05740cd95a1062255ec0a4814106a20a943c741418c0a007430f801305ae00bc1fa819d10e216a4321899b133a430c47280a500ba058427681fc82730b5c01781030202004c3f287d503ce07cc3a1817f0dba5652087c01d036100c61d283ab02020fd43f087f3260e046c399821880170b5c01781b900160fd412d83cb28c204040de842b21ca007441794e7055e1b140898df5227a1dcc8878dd3297e55a46e48141025e3acc833907d1f2600c484c400b85ae00bc0dc810107ea043c1578669003a004c005802d040e06a409c801d0c3e18f430c80f70c76277c3b79453030612dcaf4413987ea0abc36283cd075a05040d781a702721dca005c61f03720b5c017810f0cd204041fa82af0d8a004c00583850682277c0d3877301ee04e62f789cf2e15002e16b802f0372043c33481391bea007430f8747001618143228209933a268447290cf138a064c0a180590f05050e64d90e71a31002e334810107ea0f34a1083ad24c60b2c0d7800b02b2443c6df413980260b5c01787e50fc21f540ec8210821f0b5c0178263074a0eac0dc8101003a004c1fa863d021e0e1c09c819b29060c440f2873f028608448bd89de83ff081cb06851882870eacb8585ef036e069a09cc387020200b43f287d5158e0824372821303fe19f404e91650bb221ca087c2d7005e098413184b7074a0eac0dc8101003a004c31e821502720dec10b863b13be043c5a6917b0cce3a0499993070c32050c2fd4217802606e409c8385042a007430f82d7005e03dc1bd810107ea086c331910f0cfa085c1a0800b2b9a069c74085ef26665c2a10dc263074a0eac08083f50e7e5c2c10cc5ef021e069a09cc215074a0eac16b802f02020fd410c82110272277a10cc3a50756572c09c807a842b0b5c01780130fca1f843ea8ac70422084e40b9274842306a430f80f6841f346c5ac8d44841b0fd41578ee713be08dc9e683128407302c9b58ca283ff0824372824e83fb187432289a7117a266c861808927da1bdc675402197ee329c64b8021195107de5308c8083e7187400982d7005e142c9f783f50f621f943f087d50c0a05fc32282b5133626744d3825b04c6430c86788bd043a029404489af076635140fe8da283d307d40c88ee083cf1f943ea8ac702fe19a20f1c63d173d021e31e867b00a2015c2d583b7010e337a0dcc01305ae00bc1fa863d15a606e20e8ce9b2d3640da04bc097111d0676058947f07560b34a7382b482bb0eac1d2815c83370eac1d295c882bb5bf4a3f4139ab925682087cb4d22f607cc18a40379a06340401b8d0c814b325494b8ca88113043c67e40798b5616c46804061819a))) (q (ReplayFast.packedGroup 6 0x13e405e40658dae0dbc4298855100201943da87130f010376078816b04ed03561f080f509e63592069c8e3019f432c86186cd2b8102de94694a1016d01f61da82bd00f902ee05d8b7c8197252c32240b9819e3bd205ad5d71b4502c62878908813713ec614409989da2dd2049c61d028901f61af811080f7579c472899d0b7221745324079a52e42dc70c4061a2660a9a02dc16d025900d62d9803480a30f9409f403587ba05b42c685e31f85002e4098e3a8013002416b802f21ca002a015c01d1ade31946348c7118e6049462f401582da551c62685051a7d002e030800905ae00bc00983cb04b6002c28583e92a9a0054028918f0b86007401a8835005630f412282fd147e2e32028c00900260b5c01780150c0a0f2c005801d1bea187c322899b133a432c867805103b650746728cdd12ee33a2028d10b1a5d00d600e8c691a5e0a846984015aa9a0fa41e5825b1051002600582d7005e18f4004917d002a026c0284015806a002400a917d0c0a0b5c017861f0eda002c32180bf133626744d382c91c56432c86788bd00f2016c03d8609135e19249b1835d0f62058c0708b012c1256a4b748c3f2906066c5af407b920233ba02dd17d19f627fc6534051821e0074084402d803a31bc2d98c68802b00248be80151a360e6c6a24015806a002400a917d005a043c02d85b10b52002c028837b05920b5c01783ef0c0a14f41f2927d11c6278c02f83c310fa1d34378892d0ff2472c9ee90c702d6059c4fa81c111ad017e68c93e3194d016e0058009002a45f4028860505ae00bc285853d016a017a028cc65037e31c2016c009002a45f416b802f0a160074005802d0b5201442d8807b1466020c03e81c9012632a4675805b263d024e01a86f109da1bba03dc07918e6555c62f4051803a31a46888d311a5e02e4679402d802a181400e800b1ade02d43218c731a62254c6754015803a0054b69802d00a216cc04c4051821e00b68be8008802b00740058d6f001214f416b8051005a1814321899b133a430c47290cf00f200540bb810f2e42017a028c01d001635bc004917d0c0a190c4cd899d2196433c03c807b002e50740498d30801300d400e800b05ae00bc31e86050012187c058870d019602fc02880d30b56343c49a8c9c81a7007430f8d11126a327a05fc61f0c86266c4ce90cb219e01e403d941d003a3444697858b193d02c600e8b9480af33749f18c94801300d4302801d00160b5c01780090a1602c46398cfd1a62015c69383d702423f0c6a2816d0fe633aa05ccc9f068e3382058c00b006a00743028009016a02b416b802f0a1618f433d8d6f01620fbc164837b0fe649f4087899b02b102c600e80ad010602c464f811f19c102d600e800b1ade190c4ce88e51336430c16b802f004e00841f28fc327ba058c3fc88eb01064f8c0524093803a020c300864327d2266c00f90c3168634b2004c01d1f36002c004802d803a002c6b780350c0a00b4321899d11ca009c010834501260f5c0bb813f10c2346a02bc0571a6102c62d581dc815b319c2d58c688137142c0da40958c86266c86583e510864fa436d95c10b0e136c914405f8c0a351467e8abb07ae017a00ac60506ee0b2416b802f078a188c321899b133a5a4c9658d448013181404a8d6f0c86026c4ce83e5219e210c9f48fc3272e1abc0048015078228ac43d81c10e2e1a2c3cd898f09b648a409d8587123a4a84696409b9a86351465482931a4d02560568c6e8127002c6308cf301360f9467e408b98ca31b42da8c58810f0774184801787ca005a01ac00b0c7a06d416b802f0a1600d2041c01d0386344203ec1c719e501860059218806b002c31e81b5006a18140058061008a267486780791336432ca0e807b05ae25e4017407b99ba325498f8ce880f32bdc6324061803a31a46888d2b193e088c69740458c3a007408c4035803a074a016c605003a35bc321899b133a432c86188e50042009c00f81c3283a4f745474027803a048c68840219676319200bc3dd19d5004e31e81b30017004c01082d7005e002c00e83f50796096ca3081e3020220bc08181bd055e10ac36280d501a6005c8a9943e802f096c1fa82af0fce005c96782071611005e87283f50796096ca3094e7055e1b143f392632b22454c00b89c1217a17d42f782f710de1754b7840218026009c1c3837b001600b48be8605003a0b5c017850b27de1f9c41e83f500420404087861d00f6067413084e9006a30fc0d385f503e6011406e8147026602542768330808b05540f68e80806b0984080838706f645f43f383f5169a067c06e80f9026614cc0a9868f03e617543a2402780260b5c017850b0116002c009802d22fa181400e82d7005e4fbc3f383f50372043c30e803505920cf40cc9315008a23ac5ad81a722821fe42fb8061004e098407180b90e8e05fc506812b017e046c37396ed0c8613b403bc5b119fd018627f819b1471011601a82c905ae00bc98a8013005a002c0cc833d03721f9c1fa8045004e098407182af0ece0d3c505404589fe066c15782b5069e018201ac02d0016004c8be81b9021e007416b802f0a164fbc3f383f500f20c5c3798035034e17d42f78045106615ac05884390a2a0274b06913d0955011630e86050fce16a42ea86432de2266c4ce8149218623948548088806b0b5c017802d00f2) (q (ReplayFast.packedGroup 6 0x386464e8c950c2e546c652841b00ba3b9c1308263096212dc86e897280df18140c988e5127a267470c804500b3546c6724053801604040298d1b1a2a113c64d40538c3a007402994051a7e03446514053933626744d390c311ca22f49f18ca900f202941ec81a5068631d2005c3b102020fd4302801d04b606f4157874703f2002c4ef861f024a058c0a9864515fa266c4ce89a72272239486788bd0312052c02c80531a56273469740599a32575c203405380a6273467488790ca23232029caa31a7a12c426f90d70f6e10a2005c1bd0e8e181400e800b1a5604ac5a38d30801706f43a383b100160162019cd3f139a3512005c1bd07ea040412d82af0d8a1d1c3028009003a0f3c2d2815302b6069c09291530bde5324814888b0f62396a003c0030282001c0058cef192e32bc6848cf68017001c00e800b196e34ac5e0812a80170ec400386050c3a002c1ea812522d90066a8d92750ff22bfc02b400b996632ec2da8c90800f1814003800b19de03fc67b85050c3a0eec322899d11ca062c0c480330182052c0048cf70c3a273467d80e519f2141432289a1138a266c4919139195e29dc08980530eae12c407080f30032137c87d89df00fe22b46768c7d02c6242c04e806f07b61f4c86d406f98fa110c00480e502e20f3c30e863b19b2080407e80a702e607ac415820b24563a12005c6050c3e0494322899d11ca579c005806f010332cc03eccbb139a32fa005c61f024a002c037c3b114a5002e65a86171569001e005800719de32bc24f8cf680d7007465b8d2b093e04aa003c3b1000d002e0aa8cc0800f181400e861f024a001c0ae8d2a800f294c50a8cc080071814004801d0c7a001c0018cc5199233340058c9312624f8c66a88e311ca4fbc861899d19ae5c24035864b27e61fe4669815f1995002e00481bd0fb61d1c66b84ed2991000e9f7800b00060eec037801d03621874302805900fa13b468d8c9b1a320f6426981792c7604e444989730af610ea03ec0970c8a03dc1ec8139194d000e00580930202000a03ccc9f19522f34652400380fa05242768d1b179a01e41ec813319ba02040018d0f026a320203ec61f0c0a19144ce89a711ca22f401395e71c32015c03e93e301ee346a03ecca9193a2f340408ca48017002400e81bd0fb6187c3a3800b077601646778a7701fe33f467d84ed056e12c43d3899d26fe44e447290cf0a56121a02cc60500b213b468d8b4b1a31016600e861f0c8a53244cd899d1a3634c455d8d452272239486784b104de062c0c4887d21ae137c055803302961c5439187b70fd9002e1fa810104b60abc89e88570b4a1fdc0a989d50092041c047805914720b4c44140078c0a00740a0800700160eec0d8861d00de02d406483d5020604540c686452a3613b464d8d1900fa3372064c6f5196502d600580b480df33bc0648c968017001c005806f012733bc5388c9680df015430283b100de13a40a481030266072c399817480df0f541d889d880ab32cc5388c9080170154005809300de2192049c93b218613b46cf8d1a8017187c3028645133a269c47288bd004e01bc6778093001501be16d815680ab32bc6488cc1028e03da003c00700aa01ba082ccb7197e13dc65e40558776181408284e900aa051a082c01d0c3e0eec3028645134e22f40828129022a33ca094c61f0c0a19144ce90cf11ca266c89c83bb022a33bc53b8cfb031212c486b814b0f6e223406f4105995e050c70c951b195901be05a8007800e01bc2748149027a059c0998d1b179a33ba037c01d0c3e1cdc1e780070c0a002431e81450c8a312c09e899d1c220ab40988129025e23942f785d9148e0a241d481a724f601bc082900480ab052402a813309ee040c67d413389da345a02ac055039504564ce88e52bce269c45e83d51c3204cc20181392c4a0d746928c8d19d235043798114816b181430f80b50c8a051c15b8d1b19de26141458d18816b266c86180b51b3e33f409d8d44816b269c45e899d077632bc66080b5197d059e2768145803a187c3028645134e22f40b3814519e634c4b268d2c828b18140a28cfd1a860ed40814167996e32bc6608bcd197902de65b8d2b1a3a02dc64f415d9976057469f416199e24a3464b41438c3e051c0a1415d8c0a187c09280931a290516302814480a705c4029415b871a36b400f905882ab061467e40998c3e048c64d8ca7013232920a9c25b0b4a0aea0a4c4ed0255051e2768cb2828b051430f85b30126345a0a2c61f0469050e00e8cbf197a2dd465b40938ec608d40498d9e828300bc0088c5c827b0f3ca7587370d66384c48c94ff0f2e39a492686dd1c69024e4fa89f9225e024a09dc3d50271008e03383f7079e096c4448887149a008c39c8b13161619fa09cc3bb133a25144d3410387aa040a099c3b113c903fe00e8cf280b303fc02c412d9bee0002095c01d1a2103b60768000824b37d400041238c0a0002090c6630cd900be16b802e820f0eac083411f8a0e4d9c944408d8a0a023208dd2a904a102be3a380ae82330eec08c408d8c4616cc04641198bfe053c088c6230272190a039c6230c0201ca084c3e5272e160486341038c3a16cc59e40f9897a341a065c507019503c647188e501e25c4207bc6050ded03d615e957f2839002e00589e11c7503c686590c3099502562d8809481c7) (ReplayFast.packedGroup 6 0x240918019000600940108cc919ae0f94aa3813f1986334c1bf969305f1008600c8025000e000c0108d1b1a8a24c415b8467195100861f480210012048c3119547005600cc471899b13c6017c02b81590c864d4c2d48b0f03de3eb2019c3e90246063cb2780cf074a395c05f402bad320a8451640218012048c3118021002e008c12d83e5027e593c3d38d40804b00240918003004a335c1f2813f0056334a012c0070032000c31180250056346c6a287a71262432c654941d2d3233aa015c019000e048c00186230056020c68c83e71cae0dfc1e183a3012a49f467f89e3092100ae00c80070006188c01583e72d32395c1bf83a324fa238c3d3805e8057000caa38038804b00240918623003a041400b83e1004604fc6a08aab07861e9c86590c3019e1b6c99d93dd1456044407780e90ebe1d6c40287231619008e6a284f71a85005e0918cc91a3634640128d16800f00640018623003a0f2401b8009002e4e6c003812b1a56333468e8a412809001e00b8019000e181401b83c90006188c01180711cae04940198644804700641e48017273600240018023005601ba019c99b133a432c472941d00ad00ae01581a301861f8c6564023802e5a3400c40178012001c01b80030c46007400b812b1a5634b4666807b0b6a347464f8617004600a60d18cb6802f005c00480070c0a00dc00180451336267486588e5283a015c6618cdd19ce01ec66f8617004600ca00bc007006e000c311801d002e04ac69585b5193e019c5438cb6802f181401b8003008a010400b80291c8232ca020c0370032001c3028045133e22dc4ce88e507921efc0338ba702ee064c02e835d0b661b5c42a88530f621fe48e286568053000c01b80190c0a011400b83c90f7e01a43028045002e14144cf88b7001216cc014804118f100a65438028808318f436b902b2066126c81b402998ee01ec5a4865f1969005e4cd90cb0471001e01b80190006007400396892d1a048c04180171a62013c6954017801206ec00a85ab0232330a003c019000e00dc0018623003a005c0958d311a5634b430083e5280a14144cd89a127d64f9c86590c3138a327c3ff88fb103a33841028c84802f00dc0018029002e020c300801500a500a600180411a86008468d80030c4600dc69f9405133e22dc4d089c5133a23944cd91390b661414300800919ae2aec00385a5001a28948028b7d14d60374014814b0182323c4588064808318140038003006e01144cd932f0041001e01b80190006001c02896890246015404181bb008200542d58ceb091a339202ac019006e001cb468050800f0074003405180aa000c302805080ab00dc00181a300790136aa1849f1a7501066608cad00b632d201ec601198232f40468cba806f00641e4804d007a00641e4804d2aba000c00e8041006e002403588270cb601540d1806f999233743f18d0e80d7002400e806b00aa068c66e80351a2d01ae1f683c91c021cdc70985ef1afa08aa020c019009a0074b4680411729013600c80030c46007402682430c0a01ac69880f1004d01ae30283c9031e008472b96890106021c0dd816d0b5601cc64a40218c0a01440358d43194a00843ba40519a36014468b406b8b6656ac4cd90c32e4201cc654404d8006007401b80090032000c035968d009a334c0618cd70c0a0f8409f406b8032000c0c7801d010618040359689010e05b401c406b831e060400b801f106a3e5c0b6805399d604fc673404d801200641e480032d1a1efc026800903e2014c64596911949014e30295ab1336267486188e52e420174b488ca8809b0f241f3840f0f7e5a3470187371c2635f407d403999d629ec6564037996e068c0954033834632b2016c0c303463322015c1a31969008606980728033486c001c01d001200646328c6918ba1874019800318da50144e6899d18e223940108c730116579c0388c670c2e008a010c01918ca0074634861d000631b4a02899d133644e486185050c0205ba001c03300323194001802b02ca2784010402b803231cc0048c5d003a31a46328003005a31c401584f7126200dc637402d8032000c019801d18d20f24121802111c62394861899d252e4fcc62f8e57005900ce00c8c5b003a31a430e8c650c02002462e8a4b000600cc636849f0a0a50144e68c73133626744cf8c712272013447288b7174e579c8028b7d06ba319c0a5814d01825a2430b802d18de195c3d884b10eae213c42a84df0ff605a2019c009003231741dd8c650c02292c00e8c69000600cc15b899d11ca433c01095e7200a2df4633814b1c0631c427b887d10f64ebc637870f09921edc090879d055a10a4226923d20c100ce00c8c5b18ca180400e8c69000631cc01c813f18de00cc638802b126200deb4c8c58806700646328601003a31a4001968d2d12317c0568150803306a4001400b8066346a003c06b1a61000e31e81b50c0a002400e8003000e0fd4080800b198a33446648ccd076a141453a861d192612240de8cd50e8e054ca6489df19ad002e08083f5003a002c67780ff19ee18744e694050b6a33ec4cd8c970b4a1fdc86180cd13be0222005c01d00160064695803702550066005805300de04044ef8163024a187430286452dde267468b88e5003101be31d861d0202181403789cd280a16d44cd899d134e329c47288bd2bce)))) (q (q (ReplayFast.packedGroup 6 0xc0d682d7000a0f2400b83ed000e0104a8d81a912f600e2003c0050082001c31d847f002e006400e812b129e02da00cc2d701520eec302863d0aee3e6c2ed80451ed626740a78df911ca4f5c6874005803206a400d800f0032004416b863b078e099c00b83ed004a00a4002951b00da45cc31d810a800b143c3028aa70c3a00441dd8105000a2dd40f04005956600146a040298032004416b863b00360f1c1f68bf9181e0f0c011951b0f3a01b406f8bfd17ea1fe43a380288047003c0118aa6804b006c0078aa70032004431d83c7002e0fb469e83c309ee34eca8d879d00da037c3a3803c80331814012801918b6005c65d801b005629fcb4c8cb701c632b2015c0c3005632f200cc019004a00bc00d83ed005a1e74b4c952f04e2315ca278c5e805b1814016827118b900b6015827118dd00ae9a38be113d90066012802f00360f1c00b8cd118da00ac69d8a7f0f5a395c695801919c900ae5a79346804b181400b8d3d197e3904638401b8036005c012802b19763244a0b81a917f100ae00d81a900360044012802b005a2fdcaf08c9a805b006c0088025141e00ae1e18017194600ac0d48c0a8057095400b94a326de1ef44718d3b25220162012c01b0022005c69e8ca7197e00940d48c0e804b09541dc80470cd64dbc070861d11c6277c697929102f633a200dc017013e06ac004860500363904668401b802e06ac04f803b004a2b6400d402584e2328a00dc017013e009453f8b5723861fe41dd8605035600ec016801b005623c41ce82552bae4b9c64a402d9c8234aa015c3e101ea00ac6724025802e181400481ab004a030c649837519a100960d58623004a32ec65f89e71921009672091751a76441c69e4023981e13dc60640178c7a008c00b8003174e06cc93a81cb10b6287a00bc0410352008c02081cb0dce4fbc008951b01be1d1c93a87f914fe2a9c00b802d2e720f1c39a835d05c6216c01983c70c0a009401a8bf8805b0044050803717fa2fd40168bf6804718f40218007003a1814076861f009a063c31d927501be4fbc0a0847f0ff2176c7cd908d0c7e1e2c4cf8ba72e6e22dc1ae87b1109e008c696404d8086001c8b84043808206a402093ef0022037c3a380430097007455340438c0a15dc30e8105008630346a0811f1a2d010e30e83bb09ee303c07385951a31010600191708027004c5fd403f818a1bea01ec7f905ae32ec6448ce5005307ec0148929121e245c129829d01c20d2a01cc0df24ea18eca20870b069659bc030402b995a0dd464a40258c0a00ac6568cbf057a44540128cb480670a1414386a704ba012c06c402587760b5c0e6923d1b9a0092015c3bb0c0a0f1c30e802b0066039c2ca8c8080670f6c15e83bb006600a2015c61d01ce165466e4017a7de546ca4481cb0dce18ec8b980df0eca49d4360838915e255dc1278043002e2aa4015403788de325463a838f01ce46ac014403587762fd45fe82bd07b62b14019c92511ca22acaed8b7c805b177c014402b90e621d435181a080530d84562402585d2401200ccc8918da0d8400c4023948a348a010c03f1905006ea0e9175195900661f0810c802f061c3c940158aee18f433d86050c3a33bc6628cf1024e058429288e311ce23944b9897d133a12e43204003803a000c3118007002a04ac69780171a5600244e68ccc802f0054095800b000e0064001801d021e05940144015802e001c68c80151a2a048c00c80030c46006c65981250c8a0dcc4ce823f1935006e00b80151a2a048c7208002802f005400480070006188c00b8cd503ae334200bc01502460064001862300360494322899d11ca005c4e6823f0325005e0018623000e048c00a8019002e0494322899b21965074011969919d1005e0018623002a005c0038d41006a33a469e85050b66048c022899f116e26844e2899d11ca266c89c8ab30036008c5be9005018203745358b2900ca323200dc015000e000c31181a300f9005e4e684f71a750056004800b000e048c00c8003031e007431e801502ca1db400b8cc91a3213dc68b809114aa01dc05f40178016006400a81650012001c00182f92196507400d801719aa24c4649401b801600543b6801902ca002400381230006063c00e863d0122295405f85b119b5005e04c85411a8216cc03940158012000c01680070246000c00a8cb31a3213dc06a91751a2e33fc4788abd0559005600580190012001c0918003031e007431e80150122068c0a380bd195900560d181048017001c00c8003003a002c6988015196e34bc15081b0802b0064001800b000e00746988623003a00246668d2f077a0f94549812b0362046c3d38d2d2196430cb4c819726760cec670400b8012048c00c80030c46008400b83e90016332466b8cd1002a0f9409f94051986334c4cd837f2be1002e01080070006188c00580170042006400380030036013c68a401b8c46006c01189cd0ad9008e65385b51a79006e1f4862304b6593c4cd9405054234f200bc0210012005c6648cd719a2127c06140178042001c0018623001600840018007002e188c04080032a8e001c091801902260eec0118a851a3234543aa933d003639644fa816b12b20422011c3e10c46127c69e8ce50f4e0f9c1bf90cb2186045c0cb82952675005e0048123002e011401e899b218601340118cd68043) (q (ReplayFast.packedGroup 5 0x5e302894f025a345c68a875302390046005801101d60652008d689181a1884321899b2272185c605940b17e60044603852f0c7248b42fd8df7002d006631c922d0bf6005e07084af0ea6138a00ac0050c3a30449b68ca8801b001400c8d26800f00743028007154e1874321899d11ca003400e8aa7006a03e4007cc050df2343a006c0051c2a03e401840078c0a00b43108643134e22f400383d907621012003c02d0c0a1884321899b218626744728025252e002c00b800d000e03ac02b400d8c0a00b43108643133a239401280171336430c00e863d001a00541e48e570f7e176c0bb802103e23f1c0e7800e801b002c1f7825b001a03ac4ea881110ae006c02480af132d00964a78026802f181401686210c86266c8619297004a2ff437c8cdc800f005c0034025805a0094b46801d0c7a176c096850c804b18143108643133a23940038019006500463fe8df7181602cc95b400b8006002c0028cc100522fe2005c02f1332002c0178041002206a401540118016010400881a9004900d6af38d2480570f8c310801d1806301c0159689181e24c43d38bf721865a640ea4025980a006400e8c06801700bc4cc8041002200bc005802480671be4719400b87c61884002800b180602145ff402587c60014005801d180600945ff8c0f180e36ac00c802b17ee312c6024031800a002c43b801d154e18743018e4d023e2572017c041005a004200cc0192bcd00b630280050016346c608861f019500ae60681c5180500a606186f9196500960028c111816127c601402399de273467d401b803a09cc30e8605186e032c71c401991ca018a00bc4631c35003e03d8c9c800f309461a400580065b8400180050032003c8b88017000e142c011401780e2008a003c005000e00640078aa70c3a005c04d83c70c0a191400d899c80470f1c526825b29ae49d45f186908037442c66a4019800e005c31e80090136147c06d8cc90172324a003c0170c7a45c431d800708fe37dc28f801d0c3e00644bd8030803318f409b4007a2e218ec0028017003245cc06f861f1bee18140ec8645133a239400383c704b602ec7354019804a253c00283c70046005c3028019133a239401484f7003500a68858d40804b008c00b8605004a00a49b58ca4805343e43de89ed294625bc8558ca2804b4dac6534023a2e218ec16b80170c7a008c23f823a804745c431d82d7000a0fb401283c704b6008c3ce806d0d222fd442f834b044251b40e840238046009600b8bf7181e283c605401b88c63462003c605002e04b400e8aa70c3a19144ce88e500be07d40eb800680331874ad589070c89001e00b8202800b) (ReplayFast.packedGroup 4 0x5c378801901da07d200cc00b003233bc1e396992216553c66e401981da1bba00bc6f9002a048c310800b025a34540fa86450162267411f80228023003401680070b52003c00e8aa7002a18846018c1512621e9c4e68bf72186302c94b86f117fa5a6407686ef17fd003e0068007005a007400b8aa6801b000c00883c9000e002c00c96892c3200344a781f1003a036c6428c9f007e02a45fb8bf51bf23cd2006c5ab001e003200cc0110016001c00c801b01d60074b69861f0ac203b49b4401b8c0a00b400f86210035007e00285770b66007c2b0921f19ce143cba7401980220f2400385a900160064075801d01b600b43df85611f365b4c0f7803f0df2320200cc02d0c42006400dc94f003a04b46039369193d006601680070aee005e2d985610df2345a008c0032dc1001e00180072dc2181400886210c8626744728b7d002a005c0c881df11ca18140ca8b7c802b303c37c8d188023001cb708011002e005402540178016253c1e38a9f27e500460028d44800f001c016862100225b84b4486050c86266c861859f26da1be403a894f252e3372008c02d0c42001c00596e10c0a190c4ce88e516fa004437c936d002e03ac64d40178c424db43028643133644e486196890c2e18f400b817d0a1e006c64f852f003206ca00dc0a31949))) (q (ReplayFast.packedGroup 2 0x181400380451992334c4ce80c7001d00460038012801f23941ca813e801b00143108007001a332c00385ab129e3344009866b1925003630280050c42190c4cd9139218626740038cd10026143c3358c93129e05bc6644005800a335c003c003005a1884007800d000e16a400e8aa70b62005400886f919fe) (q (ReplayFast.packedGroup 1 0x2e00396e1001a002c0758cd4801b00140068011051a001c664400d800e33540028621000e00440068c930cd63342006c0112dc20034b448005129e) (ReplayFast.packedGroup 0 0x10012000c0088005000e035a002c007000a002c009828d1991)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40032 : (runProg 6 (evenMask 217) (s40032,get4 s40032 0) p40032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h39 h64 h76 h78 h80 h88 h102 h103 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s40032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3007,(R (R Z7641 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z960,(R (R Z3899 u12 12) u76 76),Z960,Z960⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4741 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2331 45),Z5615,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z147,Z3201,(R (R Z7781 u64 64) u128 128),Z147⟩,⟨Z1140,(R (R Z4083 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1841,(R (R (R Z4943 u12 12) u76 76) u102 102),Z1841,Z1841⟩,⟨Z2522,(R (R Z6806 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z334,Z3493,Z334,Z334⟩,⟨Z1346,Z4324,Z1346,Z1346⟩,⟨Z2042,(R (R Z5014 u12 12) u76 76),Z2042,Z2042⟩,⟨(R u49 Z2682 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z561 u76 76),Z3716,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1448,Z4551,Z1448,Z1448⟩,⟨Z2199,Z5348,Z2199,Z2199⟩,⟨(R Z2861 u64 64),(R (R Z7338 u24 24) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3035,(R (R Z7661 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z993,Z4004,Z993,Z993⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4823,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2385 45),Z5689,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z189 u76 76),(R Z3263 u125 125),(R (R Z7842 u64 64) u128 128),(R Z189 u76 76)⟩,⟨(R Z1173 u24 24),(R (R Z4104 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1864,(R (R Z4961 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2556 113),Z6840,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3566,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1369,Z4367,Z1369,Z1369⟩,⟨(R Z2082 u102 102),(R (R Z5038 u12 12) u76 76),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2750,(R (R Z7151 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u80 Z758 80),Z3761,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1484 93),(R Z4602 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2238,Z5430,Z2238,Z2238⟩,⟨(R Z2916 u61 61),(R (R Z7503 u24 24) u88 88),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3056,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u65 Z63 65)⟩,⟨Z1029,Z4043,Z1029,Z1029⟩,⟨(R u39 Z1770 39),(R Z4872 u102 102),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2457 u16 16),(R Z5757 u102 102),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u14 Z256 14),Z3351,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1261 29),(R (R Z4120 u12 12) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1934,(R (R Z4978 u12 12) u76 76),Z1934,Z1934⟩,⟨(R u113 Z2612 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3617,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z4446,Z1394,Z1394⟩,⟨Z2144,(R (R Z5054 u12 12) u76 76),Z2144,Z2144⟩,⟨(R Z2784 u102 102),Z7224,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3826,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1509 29),Z4667,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2266 u12 12),(R Z5475 u102 102),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2962,(R (R Z7545 u64 64) u128 128),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3088,(R (R Z7740 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R (R Z4066 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,(R (R Z4926 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u49 Z2505 49),Z5850,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3427,Z300,Z300⟩,⟨Z1321,Z4248,Z1321,Z1321⟩,⟨(R u39 Z1999 39),(R (R Z4996 u12 12) u76 76),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2661,(R (R Z6974 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3674,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1415,Z4503,Z1415,Z1415⟩,⟨Z2174,Z5246,Z2174,Z2174⟩,⟨(R u39 Z2806 39),Z7257,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z922,Z3868,Z922,Z922⟩,⟨(R u29 Z1567 29),Z4722,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2297 45),Z5569,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2985,(R (R Z7596 u64 64) u128 128),Z2985,Z2985⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3016,(R (R Z7646 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z969,(R (R Z3976 u12 12) u76 76),Z969,Z969⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4746 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2335 45),(R Z5620 u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z3208 u125 125) u128 128),Z7798,(R Z163 u12 12)⟩,⟨(R Z1145 u88 88),(R (R (R Z4087 u12 12) u76 76) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1849,(R (R Z4948 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R (R Z6818 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3503,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1352,(R Z4336 u102 102),Z1352,Z1352⟩,⟨Z2046,(R (R Z5018 u12 12) u76 76),Z2046,Z2046⟩,⟨(R u113 Z2719 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3726,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1457,Z4564,Z1457,Z1457⟩,⟨Z2209,Z5369,Z2209,Z2209⟩,⟨Z2867,(R (R Z7352 u64 64) u128 128),Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z35,Z3042,(R (R Z7665 u24 24) u88 88),Z35⟩,⟨Z1003,(R Z4015 u102 102),Z1003,Z1003⟩,⟨Z1730,Z4834,Z1730,Z1730⟩,⟨(R u45 Z2395 45),(R Z5708 u102 102),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z193 u76 76),Z3320,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1191,(R (R Z4108 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1868,(R (R Z4965 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u49 Z2577 49),Z6848,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u80 Z388 80),Z3577,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1380,Z4400,Z1380,Z1380⟩,⟨(R u45 Z2095 45),(R (R Z5042 u12 12) u76 76),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2757,Z7174,Z2757,Z2757⟩⟩,⟨⟨(R u80 Z811 80),Z3765,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1490 93),(R Z4612 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2242,Z5436,Z2242,Z2242⟩,⟨(R u113 Z2933 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3067,(R (R Z7704 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),Z4048,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1799,Z4887,Z1799,Z1799⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5798 u102 102),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3375,Z263,Z263⟩,⟨(R u93 Z1281 93),Z4204,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1943,(R (R (R Z4982 u12 12) u76 76) u102 102),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6910,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3632,Z459,Z459⟩,⟨Z1401,Z4459,Z1401,Z1401⟩,⟨Z2151,Z5197,Z2151,Z2151⟩,⟨(R u39 Z2790 39),(R (R Z7233 u24 24) u88 88),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3840,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1530 93),Z4684,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2271,Z5490,Z2271,Z2271⟩,⟨Z2969,(R (R Z7560 u64 64) u128 128),Z2969,Z2969⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3098,Z7748,(R u65 Z115 65)⟩,⟨Z1102,(R (R Z4070 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1828,(R (R Z4931 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2509 113),Z5864,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z314,Z3455,Z314,Z314⟩,⟨Z1328,Z4254,Z1328,Z1328⟩,⟨Z2030,(R (R Z5000 u12 12) u76 76),Z2030,Z2030⟩,⟨Z2666,(R (R Z6991 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z529,Z3680,Z529,Z529⟩,⟨Z1422,Z4510,Z1422,Z1422⟩,⟨Z2182,Z5265,Z2182,Z2182⟩,⟨Z2818,(R (R Z7271 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z927,Z3876,Z927,Z927⟩,⟨(R u93 Z1581 93),Z4727,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2303 45),Z5588,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2989,(R (R Z7611 u64 64) u128 128),Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3026,(R (R Z7652 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z983,Z3991,Z983,Z983⟩,⟨Z1659,(R (R Z4750 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5641,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z3233 u61 61) u64 64),(R (R Z7807 u64 64) u128 128),(R Z167 u12 12)⟩,⟨Z1160,(R (R Z4096 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1853,(R (R Z4952 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3531,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1356,Z4350,Z1356,Z1356⟩,⟨Z2073,(R (R (R Z5023 u12 12) u76 76) u102 102),Z2073,Z2073⟩,⟨Z2736,(R (R Z7111 u24 24) u88 88),Z2736,Z2736⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3737,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1464 u76 76),Z4576,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2223,Z5378,Z2223,Z2223⟩,⟨(R Z2889 u88 88),Z7372,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3046,(R (R Z7671 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R Z1014 u24 24),Z4026,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1737,(R Z4840 u102 102),Z1737,Z1737⟩,⟨(R u109 Z2409 109),Z5716,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3327,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R (R Z4112 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z4969 u12 12) u76 76),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2588 49),Z6857,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 Z397 80),Z3591,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1384,Z4420,Z1384,Z1384⟩,⟨(R u109 Z2115 109),(R (R Z5046 u12 12) u76 76),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2769,Z7186,Z2769,Z2769⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z3774,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u29 Z1501 29),(R Z4618 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2247,Z5454,Z2247,Z2247⟩,⟨Z2946,Z7513,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3076,(R (R Z7717 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R Z1041 u88 88),(R (R Z4056 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1814 u103 103),Z4900,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u80 Z2476 80),(R Z5803 u102 102),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z270,Z3395,Z270,Z270⟩,⟨(R u93 Z1293 93),Z4215,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1949,(R (R Z4987 u12 12) u76 76),Z1949,Z1949⟩,⟨Z2635,Z6954,Z2635,Z2635⟩⟩,⟨⟨(R Z483 u12 12),Z3641,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1407,Z4472,Z1407,Z1407⟩,⟨Z2158,Z5222,Z2158,Z2158⟩,⟨Z2794,Z7238,Z2794,Z2794⟩⟩,⟨⟨Z895,Z3848,Z895,Z895⟩,⟨Z1553,Z4691,Z1553,Z1553⟩,⟨Z2279,Z5508,Z2279,Z2279⟩,⟨Z2973,(R (R Z7568 u24 24) u88 88),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3102,(R (R Z7758 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),(R (R Z4074 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1832,(R (R Z4935 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u113 Z2513 113),(R (R Z6752 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3462,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1335,Z4274,Z1335,Z1335⟩,⟨(R u39 Z2034 39),(R (R Z5005 u12 12) u76 76),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2671,(R (R Z7008 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z536 u12 12),Z3688,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1431,Z4516,Z1431,Z1431⟩,⟨Z2186,Z5309,Z2186,Z2186⟩,⟨Z2831,Z7317,Z2831,Z2831⟩⟩,⟨⟨Z931,Z3880,Z931,Z931⟩,⟨(R u93 Z1591 93),Z4732,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2314 109),(R Z5599 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,(R (R Z7631 u64 64) u128 128),Z2993,Z2993⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3031,(R (R Z7656 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z988,Z3999,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4812,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5653,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩⟩,⟨⟨Z180,(R (R Z3258 u125 125) u128 128),(R (R Z7817 u64 64) u128 128),Z180⟩,⟨(R Z1169 u24 24),(R (R Z4100 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1860,(R (R Z4956 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u113 Z2552 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,Z3542,Z360,Z360⟩,⟨Z1360,Z4360,Z1360,Z1360⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R (R Z5027 u12 12) u76 76) u102 102),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2744,(R (R Z7116 u24 24) u88 88),Z2744,Z2744⟩⟩,⟨⟨(R Z750 u13 13),Z3756,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1473 29),Z4587,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2233,(R Z5386 u102 102),Z2233,Z2233⟩,⟨Z2893,(R (R Z7489 u24 24) u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3050,(R (R Z7679 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1019,Z4035,Z1019,Z1019⟩,⟨(R Z1761 u102 102),(R Z4859 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u109 Z2421 109),(R Z5722 u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3335,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1200,(R (R Z4116 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1925,(R (R Z4974 u12 12) u76 76),Z1925,Z1925⟩,⟨(R u113 Z2602 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3613,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,(R Z4435 u102 102),Z1390,Z1390⟩,⟨(R u109 Z2128 109),(R (R Z5050 u12 12) u76 76),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2778,Z7210,Z2778,Z2778⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z3801,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u29 Z1505 29),Z4660,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2254,Z5460,Z2254,Z2254⟩,⟨Z2957,Z7524,Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3081,(R (R Z7732 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1065,(R (R Z4062 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1819,(R (R Z4922 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u49 Z2492 49),(R Z5810 u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3418,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1309,Z4231,Z1309,Z1309⟩,⟨(R u39 Z1989 39),(R (R Z4991 u12 12) u76 76),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2651,Z6967,Z2651,Z2651⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3652,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1411,Z4490,Z1411,Z1411⟩,⟨Z2165,Z5231,Z2165,Z2165⟩,⟨(R u39 Z2801 39),(R (R Z7247 u64 64) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z907,Z3860,Z907,Z907⟩,⟨(R u29 Z1557 29),Z4714,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2290 u76 76),Z5547,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2979,(R (R Z7573 u24 24) u88 88),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3179 u61 61) u64 64),Z7770,(R u65 Z129 65)⟩,⟨Z1127,(R (R Z4078 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1837,(R (R Z4939 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u113 Z2517 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3467,Z328,Z328⟩,⟨Z1342,Z4312,Z1342,Z1342⟩,⟨(R u39 Z2038 39),(R (R Z5009 u12 12) u76 76),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2675,Z7019,Z2675,Z2675⟩⟩,⟨⟨Z556,Z3707,Z556,Z556⟩,⟨Z1441,Z4539,Z1441,Z1441⟩,⟨Z2191,Z5317,Z2191,Z2191⟩,⟨(R Z2837 u103 103),(R (R Z7331 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z936,Z3884,Z936,Z936⟩,⟨(R u93 Z1595 93),(R (R Z4737 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2322 109),(R Z5608 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R (R Z7636 u24 24) u88 88),Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3009,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u1 Z5 1)⟩,⟨Z962,(R (R Z3973 u12 12) u76 76),Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z4742 u12 12) u76 76) u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),Z5616,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z148,(R (R Z3205 u125 125) u128 128),(R (R Z7790 u64 64) u128 128),Z148⟩,⟨(R Z1142 u88 88),(R (R Z4084 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1845,(R (R Z4945 u12 12) u76 76),Z1845,Z1845⟩,⟨(R u49 Z2523 49),Z6811,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z340,Z3495,Z340,Z340⟩,⟨Z1348,Z4328,Z1348,Z1348⟩,⟨Z2043,(R (R Z5015 u12 12) u76 76),Z2043,Z2043⟩,⟨(R Z2705 u61 61),(R (R Z7041 u24 24) u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z562 u76 76),Z3718,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1450,Z4552,Z1450,Z1450⟩,⟨Z2203,Z5353,Z2203,Z2203⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7341 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3037,(R (R Z7662 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z997,Z4007,Z997,Z997⟩,⟨Z1712,Z4824,Z1712,Z1712⟩,⟨(R u45 Z2386 45),Z5691,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z190,Z3317,(R (R Z7847 u64 64) u128 128),Z190⟩,⟨Z1174,(R (R Z4105 u12 12) u76 76),Z1174,Z1174⟩,⟨Z1865,(R (R Z4962 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u113 Z2557 113),Z6841,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3572,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1370,Z4368,Z1370,Z1370⟩,⟨Z2083,(R (R Z5039 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2751,(R (R Z7157 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨(R u80 Z759 80),Z3762,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1485 93),(R Z4604 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2239,Z5432,Z2239,Z2239⟩,⟨(R u113 Z2921 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3060,Z7689,(R u65 Z64 65)⟩,⟨Z1030,Z4044,Z1030,Z1030⟩,⟨(R u39 Z1782 39),(R Z4873 u102 102),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5770,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u14 Z258 14),Z3352,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u29 Z1266 29),Z4196,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1936,(R (R Z4979 u12 12) u76 76),Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z6890,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3618,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z4454,Z1395,Z1395⟩,⟨Z2145,(R (R Z5055 u12 12) u76 76),Z2145,Z2145⟩,⟨(R Z2785 u102 102),Z7225,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3827,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z4668,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2268 u12 12),(R Z5476 u102 102),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2964,Z7546,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3092,Z7741,(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),(R (R Z4067 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,(R (R Z4927 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2506 113),Z5851,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z3451,Z308,Z308⟩,⟨Z1322,Z4250,Z1322,Z1322⟩,⟨(R u39 Z2001 39),(R (R Z4997 u12 12) u76 76),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2662,(R (R Z6979 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨Z512,Z3675,Z512,Z512⟩,⟨Z1417,Z4504,Z1417,Z1417⟩,⟨Z2175,Z5247,Z2175,Z2175⟩,⟨(R u39 Z2807 39),Z7258,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z923,Z3873,Z923,Z923⟩,⟨(R u29 Z1568 29),Z4723,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2298 45),Z5576,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2986,(R (R Z7604 u64 64) u128 128),Z2986,Z2986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3017,(R (R Z7647 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z971,Z3983,Z971,Z971⟩,⟨(R u80 Z1638 80),(R (R Z4747 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5621 u102 102),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z164,(R Z3209 u125 125),Z7800,Z164⟩,⟨Z1146,(R (R (R Z4088 u12 12) u76 76) u102 102),Z1146,Z1146⟩,⟨Z1850,(R (R Z4949 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u49 Z2527 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3505,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1353,Z4342,Z1353,Z1353⟩,⟨Z2047,(R (R Z5019 u12 12) u76 76),Z2047,Z2047⟩,⟨(R u113 Z2720 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3729,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1460 u76 76),Z4565,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2210,(R Z5373 u102 102),Z2210,Z2210⟩,⟨Z2869,(R (R Z7361 u64 64) u128 128),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3043,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u1 Z36 1)⟩,⟨Z1004,(R Z4016 u102 102),Z1004,Z1004⟩,⟨Z1734,Z4836,Z1734,Z1734⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5710,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3323,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1192,(R (R Z4109 u12 12) u76 76),Z1192,Z1192⟩,⟨Z1869,(R (R Z4966 u12 12) u76 76),Z1869,Z1869⟩,⟨(R u49 Z2578 49),Z6849,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3581,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1381,Z4412,Z1381,Z1381⟩,⟨(R u45 Z2096 45),(R (R Z5043 u12 12) u76 76),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2759,Z7175,Z2759,Z2759⟩⟩,⟨⟨(R u80 Z812 80),Z3767,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1493 93),(R Z4614 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2243,Z5438,Z2243,Z2243⟩,⟨(R u113 Z2934 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3068,Z7705,(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),(R (R Z4053 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1800,Z4888,Z1800,Z1800⟩,⟨(R u80 Z2468 80),(R Z5800 u102 102),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u14 Z264 14),Z3382,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1286 93),Z4206,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1945,(R (R Z4984 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u113 Z2617 113),(R (R Z6931 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3633,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1402,Z4462,Z1402,Z1402⟩,⟨Z2152,Z5205,Z2152,Z2152⟩,⟨Z2791,(R (R Z7234 u24 24) u88 88),Z2791,Z2791⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3843,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),Z4686,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2273,Z5499,Z2273,Z2273⟩,⟨Z2970,(R (R Z7563 u64 64) u128 128),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3099 u128 128),Z7749,(R u65 Z116 65)⟩,⟨Z1105,(R (R Z4071 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1829,(R (R Z4932 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u113 Z2510 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3456,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1329,Z4256,Z1329,Z1329⟩,⟨(R u39 Z2031 39),(R (R Z5001 u12 12) u76 76),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2667,Z6993,Z2667,Z2667⟩⟩,⟨⟨Z530,Z3682,Z530,Z530⟩,⟨Z1424,Z4512,Z1424,Z1424⟩,⟨Z2183,(R Z5283 u102 102),Z2183,Z2183⟩,⟨Z2820,(R (R Z7277 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z928,Z3877,Z928,Z928⟩,⟨(R u93 Z1582 93),Z4728,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2306 45),(R Z5589 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2990,Z7612,Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3028,(R (R Z7653 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z984,Z3992,Z984,Z984⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4789,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2356 109),Z5643,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z173,(R (R Z3234 u61 61) u64 64),(R (R Z7811 u64 64) u128 128),Z173⟩,⟨Z1161,(R (R Z4097 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1854,(R (R Z4953 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u113 Z2549 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z353,Z3536,Z353,Z353⟩,⟨Z1357,Z4354,Z1357,Z1357⟩,⟨Z2074,(R (R (R Z5024 u12 12) u76 76) u102 102),Z2074,Z2074⟩,⟨Z2737,(R (R Z7112 u24 24) u88 88),Z2737,Z2737⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z3738,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1465 u76 76),Z4580,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2225,Z5380,Z2225,Z2225⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7376 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3047,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R u1 Z40 1)⟩,⟨(R Z1015 u24 24),Z4028,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1752,Z4847,Z1752,Z1752⟩,⟨(R u109 Z2411 109),(R Z5718 u102 102),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3328,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R (R Z4113 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z1879 45),(R (R (R Z4970 u12 12) u76 76) u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2589 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3594,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1385,Z4422,Z1385,Z1385⟩,⟨(R u109 Z2116 109),(R (R Z5047 u12 12) u76 76),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2771,Z7202,Z2771,Z2771⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z3793,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u29 Z1502 29),(R Z4620 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2248,(R Z5455 u102 102),Z2248,Z2248⟩,⟨Z2947,Z7515,Z2947,Z2947⟩⟩⟩,⟨⟨⟨Z87,(R Z3077 u64 64),(R (R Z7726 u64 64) u128 128),Z87⟩,⟨Z1042,(R (R Z4058 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1815,Z4901,Z1815,Z1815⟩,⟨(R u80 Z2479 80),(R Z5806 u102 102),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z276,Z3399,Z276,Z276⟩,⟨(R u93 Z1299 93),Z4216,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1980 39),(R (R Z4988 u12 12) u76 76),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2639,(R (R Z6958 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨Z495,Z3642,Z495,Z495⟩,⟨Z1408,(R Z4478 u102 102),Z1408,Z1408⟩,⟨Z2159,(R Z5226 u102 102),Z2159,Z2159⟩,⟨(R u39 Z2795 39),Z7240,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z900,Z3852,Z900,Z900⟩,⟨(R u29 Z1554 29),Z4692,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2280,Z5509,Z2280,Z2280⟩,⟨Z2975,(R (R Z7569 u24 24) u88 88),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3103 u128 128),(R (R Z7762 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),(R (R Z4075 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1833,(R (R Z4936 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 Z2514 113),Z6754,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u39 Z319 39),Z3463,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1336,Z4276,Z1336,Z1336⟩,⟨(R u39 Z2035 39),(R (R Z5006 u12 12) u76 76),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2672,Z7009,Z2672,Z2672⟩⟩,⟨⟨Z550,Z3697,Z550,Z550⟩,⟨(R Z1437 u12 12),(R Z4519 u102 102),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2187,Z5310,Z2187,Z2187⟩,⟨(R Z2834 u103 103),Z7318,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z932,Z3881,Z932,Z932⟩,⟨(R u93 Z1592 93),(R (R Z4734 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2315 109),Z5601,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,(R (R Z7633 u24 24) u88 88),Z2994,Z2994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3032,(R (R Z7657 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z989,Z4000,Z989,Z989⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4813,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,(R Z5654 u102 102),Z2382,Z2382⟩⟩,⟨⟨Z183,(R (R Z3259 u125 125) u128 128),(R (R Z7826 u64 64) u128 128),Z183⟩,⟨(R Z1170 u24 24),(R (R Z4101 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1861,(R (R (R Z4957 u12 12) u76 76) u102 102),Z1861,Z1861⟩,⟨(R u113 Z2553 113),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z366,Z3543,Z366,Z366⟩,⟨Z1362,Z4362,Z1362,Z1362⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R (R Z5028 u12 12) u76 76) u102 102),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2745,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u80 Z755 80),Z3758,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1474 29),Z4588,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,Z5399,Z2235,Z2235⟩,⟨(R u49 Z2895 49),Z7494,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3051,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u1 Z44 1)⟩,⟨Z1023,Z4036,Z1023,Z1023⟩,⟨Z1762,Z4864,Z1762,Z1762⟩,⟨(R u109 Z2424 109),(R Z5724 u102 102),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z247,Z3337,Z247,Z247⟩,⟨Z1254,(R (R Z4117 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1927,(R (R Z4975 u12 12) u76 76),Z1927,Z1927⟩,⟨(R u113 Z2603 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3614,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1391,(R Z4436 u102 102),Z1391,Z1391⟩,⟨Z2133,(R (R Z5051 u12 12) u76 76),Z2133,Z2133⟩,⟨(R Z2781 u102 102),(R (R Z7214 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z830,Z3811,Z830,Z830⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4662,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2256,Z5462,Z2256,Z2256⟩,⟨Z2958,Z7526,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3082,Z7733,(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R (R Z4063 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,(R (R Z4923 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2494 49),(R Z5811 u102 102),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3420,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1310,Z4240,Z1310,Z1310⟩,⟨(R u39 Z1993 39),(R (R Z4992 u12 12) u76 76),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2652,(R (R Z6971 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3654,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1412,Z4492,Z1412,Z1412⟩,⟨Z2166,Z5232,Z2166,Z2166⟩,⟨Z2802,Z7248,Z2802,Z2802⟩⟩,⟨⟨Z908,Z3861,Z908,Z908⟩,⟨(R u29 Z1564 29),Z4715,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2291 u76 76),Z5550,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2982,(R (R Z7576 u24 24) u88 88),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3181 u61 61) u64 64),Z7771,(R u65 Z130 65)⟩,⟨Z1128,(R (R Z4079 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1838,(R (R Z4940 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2518 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z329,Z3488,Z329,Z329⟩,⟨Z1343,Z4318,Z1343,Z1343⟩,⟨(R u39 Z2039 39),(R (R Z5010 u12 12) u76 76),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2676,(R (R Z7021 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z557,Z3708,Z557,Z557⟩,⟨Z1443,Z4540,Z1443,Z1443⟩,⟨Z2192,Z5323,Z2192,Z2192⟩,⟨(R Z2838 u103 103),(R (R Z7332 u24 24) u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z941,Z3885,Z941,Z941⟩,⟨Z1604,(R (R Z4738 u12 12) u76 76),Z1604,Z1604⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5610,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3002,(R (R Z7637 u24 24) u88 88),Z3002,Z3002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3011,(R (R Z7643 u24 24) u88 88),(R u1 Z10 1)⟩,⟨Z967,(R (R Z3974 u12 12) u76 76),Z967,Z967⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4744 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5618 u102 102),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z160,(R (R Z3206 u125 125) u128 128),(R (R Z7795 u64 64) u128 128),Z160⟩,⟨(R Z1143 u88 88),(R (R (R Z4085 u12 12) u76 76) u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1846,(R (R Z4946 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u49 Z2524 49),Z6816,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z343,Z3496,Z343,Z343⟩,⟨Z1349,Z4330,Z1349,Z1349⟩,⟨Z2044,(R (R Z5016 u12 12) u76 76),Z2044,Z2044⟩,⟨(R u113 Z2708 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3719,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1452,(R Z4556 u102 102),Z1452,Z1452⟩,⟨Z2204,Z5358,Z2204,Z2204⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3038,(R (R Z7663 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z998,Z4011,Z998,Z998⟩,⟨Z1723,Z4827,Z1723,Z1723⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5698,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3318,(R (R Z7848 u64 64) u128 128),(R Z191 u76 76)⟩,⟨Z1187,(R (R Z4106 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1866,(R (R Z4963 u12 12) u76 76),Z1866,Z1866⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3574,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1374,Z4374,Z1374,Z1374⟩,⟨(R u45 Z2084 45),(R (R Z5040 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2753,(R (R Z7162 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u80 Z760 80),Z3763,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1486 93),(R Z4607 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2240,Z5433,Z2240,Z2240⟩,⟨(R u113 Z2927 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3061,Z7690,(R u65 Z65 65)⟩,⟨Z1031,Z4046,Z1031,Z1031⟩,⟨(R u39 Z1783 39),(R Z4874 u102 102),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5775,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u14 Z261 14),Z3357,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1273 29),Z4199,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1937,(R (R Z4980 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2614 113),Z6907,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3619,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,Z4456,Z1396,Z1396⟩,⟨Z2146,(R (R Z5056 u12 12) u76 76),Z2146,Z2146⟩,⟨(R Z2786 u102 102),(R (R Z7227 u24 24) u88 88),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3829,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z4676,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2269,(R Z5477 u102 102),Z2269,Z2269⟩,⟨Z2965,Z7547,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3093,Z7742,(R u1 Z103 1)⟩,⟨Z1091,(R (R Z4068 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1826,(R (R (R Z4928 u12 12) u76 76) u102 102),Z1826,Z1826⟩,⟨(R u113 Z2507 113),Z5852,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3452,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1323,Z4251,Z1323,Z1323⟩,⟨(R u39 Z2002 39),(R (R Z4998 u12 12) u76 76),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2663,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z524,Z3677,Z524,Z524⟩,⟨Z1418,Z4506,Z1418,Z1418⟩,⟨Z2179,Z5255,Z2179,Z2179⟩,⟨Z2815,Z7265,Z2815,Z2815⟩⟩,⟨⟨Z924,Z3874,Z924,Z924⟩,⟨(R u29 Z1569 29),Z4724,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2299 45),Z5583,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2987,Z7607,Z2987,Z2987⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3018,(R (R Z7649 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z979,Z3984,Z979,Z979⟩,⟨(R u80 Z1644 80),(R (R Z4748 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2337 45),Z5634,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z165 u12 12),Z3211,(R (R Z7802 u64 64) u128 128),(R Z165 u12 12)⟩,⟨(R Z1147 u88 88),(R (R Z4094 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1851,(R (R Z4950 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u49 Z2530 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3512,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1354,Z4343,Z1354,Z1354⟩,⟨Z2048,(R (R Z5020 u12 12) u76 76),Z2048,Z2048⟩,⟨(R Z2731 u125 125),(R (R Z7109 u24 24) u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3733,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1462 u76 76),Z4567,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2212,Z5375,Z2212,Z2212⟩,⟨Z2872,Z7362,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3044,(R (R Z7668 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z1005,Z4023,Z1005,Z1005⟩,⟨Z1735,Z4837,Z1735,Z1735⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5713,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3325,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1193,(R (R Z4110 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1870,(R (R Z4967 u12 12) u76 76),Z1870,Z1870⟩,⟨(R u49 Z2579 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z392,Z3582,Z392,Z392⟩,⟨Z1382,Z4414,Z1382,Z1382⟩,⟨Z2107,(R (R Z5044 u12 12) u76 76),Z2107,Z2107⟩,⟨Z2762,Z7177,Z2762,Z2762⟩⟩,⟨⟨(R u80 Z813 80),Z3769,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z4615 u102 102),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2244,Z5448,Z2244,Z2244⟩,⟨(R u113 Z2939 113),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3072,Z7707,(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R (R Z4054 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1812 u103 103),Z4894,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u80 Z2470 80),(R Z5801 u102 102),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u14 Z265 14),Z3392,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1287 93),Z4208,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1946,(R (R Z4985 u12 12) u76 76),Z1946,Z1946⟩,⟨Z2628,(R (R Z6947 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z476 14),Z3637,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1404,Z4466,Z1404,Z1404⟩,⟨Z2156,(R Z5213 u102 102),Z2156,Z2156⟩,⟨Z2792,(R (R Z7235 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z883,Z3845,Z883,Z883⟩,⟨(R u93 Z1533 93),Z4688,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2274,Z5501,Z2274,Z2274⟩,⟨Z2971,(R (R Z7565 u64 64) u128 128),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3100 u128 128),Z7751,(R u65 Z117 65)⟩,⟨Z1114,(R (R Z4072 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1830,(R (R Z4933 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u113 Z2511 113),Z6726,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3458,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1330,Z4260,Z1330,Z1330⟩,⟨(R u39 Z2032 39),(R (R Z5002 u12 12) u76 76),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2668,Z6994,Z2668,Z2668⟩⟩,⟨⟨Z531,Z3684,Z531,Z531⟩,⟨Z1426,Z4513,Z1426,Z1426⟩,⟨Z2184,(R Z5284 u102 102),Z2184,Z2184⟩,⟨Z2822,(R (R Z7291 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z929,Z3878,Z929,Z929⟩,⟨(R u93 Z1583 93),Z4730,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5596,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2991,(R (R Z7617 u64 64) u128 128),Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3029,(R (R Z7654 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z985,Z3995,Z985,Z985⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4790 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2358 109),Z5651,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z174,(R (R Z3235 u61 61) u64 64),(R (R Z7814 u64 64) u128 128),Z174⟩,⟨Z1164,(R (R Z4098 u12 12) u76 76),Z1164,Z1164⟩,⟨Z1856,(R (R Z4954 u12 12) u76 76),Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z354,Z3538,Z354,Z354⟩,⟨Z1358,Z4358,Z1358,Z1358⟩,⟨Z2075,(R (R (R Z5025 u12 12) u76 76) u102 102),Z2075,Z2075⟩,⟨Z2742,(R (R Z7114 u24 24) u88 88),Z2742,Z2742⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3739,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1468 29),Z4583,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2230,Z5381,Z2230,Z2230⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7382 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3048,(R (R Z7674 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1017,Z4032,Z1017,Z1017⟩,⟨(R Z1759 u102 102),Z4852,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u109 Z2412 109),(R Z5720 u102 102),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3331,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R (R Z4114 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z4972 u12 12) u76 76),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2590 49),Z6863,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3595,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1386,Z4426,Z1386,Z1386⟩,⟨(R u109 Z2121 109),(R (R Z5048 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2773,(R (R Z7203 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z3794,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4652,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2250,Z5457,Z2250,Z2250⟩,⟨Z2950,Z7519,Z2950,Z2950⟩⟩⟩,⟨⟨⟨Z88,(R Z3078 u64 64),(R (R Z7729 u64 64) u128 128),Z88⟩,⟨(R u29 Z1044 29),(R (R Z4060 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),Z4903,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2482 u128 128),(R Z5807 u102 102),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z285,Z3412,Z285,Z285⟩,⟨Z1304,(R Z4220 u102 102),Z1304,Z1304⟩,⟨(R u39 Z1984 39),(R (R Z4989 u12 12) u76 76),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2645,(R (R Z6959 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨Z505,Z3644,Z505,Z505⟩,⟨Z1409,(R Z4479 u102 102),Z1409,Z1409⟩,⟨Z2161,Z5229,Z2161,Z2161⟩,⟨Z2796,Z7241,Z2796,Z2796⟩⟩,⟨⟨Z904,Z3854,Z904,Z904⟩,⟨(R u29 Z1555 29),Z4708,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2282,Z5518,Z2282,Z2282⟩,⟨Z2976,(R (R Z7570 u24 24) u88 88),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3104 u128 128),(R (R Z7767 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1120,(R (R Z4076 u12 12) u76 76),Z1120,Z1120⟩,⟨Z1834,(R (R Z4937 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u113 Z2515 113),Z6755,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3464,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1337,(R Z4280 u102 102),Z1337,Z1337⟩,⟨(R u39 Z2036 39),(R (R Z5007 u12 12) u76 76),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2673,(R (R Z7015 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z551,Z3704,Z551,Z551⟩,⟨(R Z1439 u12 12),(R Z4520 u102 102),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2188,Z5311,Z2188,Z2188⟩,⟨Z2835,(R (R Z7319 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨Z933,Z3882,Z933,Z933⟩,⟨(R u93 Z1593 93),(R (R Z4735 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2318 109),Z5603,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2996,(R (R Z7634 u24 24) u88 88),Z2996,Z2996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3033,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R u65 Z28 65)⟩,⟨Z991,Z4002,Z991,Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4814,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),Z5668,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z186,(R (R Z3260 u125 125) u128 128),(R (R Z7831 u64 64) u128 128),Z186⟩,⟨(R Z1171 u24 24),(R (R Z4102 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1862,(R (R Z4959 u12 12) u76 76),Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3560,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1364,Z4364,Z1364,Z1364⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z5036 u12 12) u76 76),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2748,(R (R Z7136 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u80 Z756 80),Z3759,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1477 29),(R Z4594 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2236,Z5408,Z2236,Z2236⟩,⟨(R u49 Z2901 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3052,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u1 Z45 1)⟩,⟨Z1024,Z4040,Z1024,Z1024⟩,⟨(R Z1763 u102 102),Z4865,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2435,Z5734,Z2435,Z2435⟩⟩,⟨⟨(R u14 Z249 14),Z3339,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1255 29),(R (R Z4118 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1930,(R (R Z4976 u12 12) u76 76),Z1930,Z1930⟩,⟨(R u113 Z2604 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3615,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z4442,Z1392,Z1392⟩,⟨Z2136,(R (R Z5052 u12 12) u76 76),Z2136,Z2136⟩,⟨Z2782,(R (R Z7215 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3813,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),Z4663,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2259,Z5463,Z2259,Z2259⟩,⟨Z2959,(R (R Z7530 u64 64) u128 128),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3086,Z7734,(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R (R Z4064 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R (R Z4924 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2496 49),(R Z5812 u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3422,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1316,Z4244,Z1316,Z1316⟩,⟨(R u39 Z1996 39),(R (R (R Z4993 u12 12) u76 76) u102 102),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2659,(R (R Z6972 u24 24) u88 88),Z2659,Z2659⟩⟩,⟨⟨(R Z509 u76 76),Z3671,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1413,Z4498,Z1413,Z1413⟩,⟨Z2170,Z5233,Z2170,Z2170⟩,⟨(R u39 Z2804 39),Z7249,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z920,Z3864,Z920,Z920⟩,⟨(R u29 Z1565 29),Z4716,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2293 u76 76),(R Z5553 u102 102),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2983,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z2983,Z2983⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3182 u61 61) u64 64),(R (R Z7775 u64 64) u128 128),Z139⟩,⟨Z1131,(R (R Z4080 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1839,(R (R Z4941 u12 12) u76 76),Z1839,Z1839⟩,⟨(R u113 Z2519 113),Z6799,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z331,Z3489,Z331,Z331⟩,⟨Z1344,Z4320,Z1344,Z1344⟩,⟨(R u39 Z2040 39),(R (R Z5011 u12 12) u76 76),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2677,(R (R Z7026 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R Z559 u76 76),Z3710,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1444,Z4546,Z1444,Z1444⟩,⟨Z2197,Z5334,Z2197,Z2197⟩,⟨(R Z2839 u103 103),(R (R Z7335 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z953,Z3886,Z953,Z953⟩,⟨Z1606,(R (R Z4739 u12 12) u76 76),Z1606,Z1606⟩,⟨Z2329,Z5611,Z2329,Z2329⟩,⟨Z3005,(R (R Z7638 u24 24) u88 88),Z3005,Z3005⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3015,(R (R Z7644 u24 24) u88 88),(R u1 Z11 1)⟩,⟨Z968,(R (R Z3975 u12 12) u76 76),Z968,Z968⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4745 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2334 45),(R Z5619 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z3207 u125 125) u128 128),Z7797,(R Z162 u12 12)⟩,⟨(R Z1144 u88 88),(R (R (R Z4086 u12 12) u76 76) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1847,(R (R Z4947 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u49 Z2525 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z347,Z3498,Z347,Z347⟩,⟨Z1350,Z4332,Z1350,Z1350⟩,⟨Z2045,(R (R Z5017 u12 12) u76 76),Z2045,Z2045⟩,⟨(R u113 Z2714 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3722,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1454,Z4563,Z1454,Z1454⟩,⟨Z2205,Z5363,Z2205,Z2205⟩,⟨(R (R Z2866 u24 24) u64 64),Z7351,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3041,(R (R Z7664 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z999,Z4012,Z999,Z999⟩,⟨Z1729,Z4831,Z1729,Z1729⟩,⟨(R u45 Z2394 45),Z5701,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z192 u76 76),Z3319,(R (R Z7850 u64 64) u128 128),(R Z192 u76 76)⟩,⟨Z1190,(R (R Z4107 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1867,(R (R Z4964 u12 12) u76 76),Z1867,Z1867⟩,⟨Z2574,(R (R Z6847 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R u80 Z384 80),Z3575,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1376,Z4384,Z1376,Z1376⟩,⟨(R u45 Z2089 45),(R (R Z5041 u12 12) u76 76),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2754,(R (R Z7169 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z776 u77 77),Z3764,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1489 93),(R Z4608 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,(R Z5434 u102 102),Z2241,Z2241⟩,⟨(R u113 Z2928 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3062,(R (R Z7696 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1035,Z4047,Z1035,Z1035⟩,⟨Z1789,(R Z4875 u102 102),Z1789,Z1789⟩,⟨(R (R Z2460 u16 16) u64 64),Z5785,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u14 Z262 14),Z3372,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1278,Z4200,Z1278,Z1278⟩,⟨Z1940,(R (R Z4981 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2615 113),Z6909,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3620,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1400,Z4458,Z1400,Z1400⟩,⟨Z2150,Z5196,Z2150,Z2150⟩,⟨Z2787,(R (R Z7230 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3830,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z4682,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2270,(R Z5479 u102 102),Z2270,Z2270⟩,⟨Z2968,(R (R Z7551 u64 64) u128 128),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3094,(R (R Z7747 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1095,(R (R Z4069 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1827,(R (R Z4930 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2508 113),Z5853,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3454,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1327,Z4252,Z1327,Z1327⟩,⟨(R u39 Z2003 39),(R (R Z4999 u12 12) u76 76),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2665,Z6987,Z2665,Z2665⟩⟩,⟨⟨Z525,Z3679,Z525,Z525⟩,⟨Z1420,Z4508,Z1420,Z1420⟩,⟨Z2181,Z5257,Z2181,Z2181⟩,⟨Z2817,Z7267,Z2817,Z2817⟩⟩,⟨⟨Z926,Z3875,Z926,Z926⟩,⟨(R u93 Z1580 93),Z4726,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2302 45),Z5584,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2988,Z7609,Z2988,Z2988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3023,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u65 Z21 65)⟩,⟨Z980,Z3990,Z980,Z980⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z4749 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5639,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z3232 u61 61) u64 64),Z7805,(R Z166 u12 12)⟩,⟨Z1148,(R (R Z4095 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1852,(R (R Z4951 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u49 Z2531 49),(R (R Z6821 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3525,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1355,Z4346,Z1355,Z1355⟩,⟨Z2050,(R (R (R Z5022 u12 12) u76 76) u102 102),Z2050,Z2050⟩,⟨Z2734,(R (R Z7110 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z724,Z3735,Z724,Z724⟩,⟨(R Z1463 u76 76),Z4568,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2214,Z5376,Z2214,Z2214⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7369 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3045,(R (R Z7670 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1009,Z4024,Z1009,Z1009⟩,⟨Z1736,Z4839,Z1736,Z1736⟩,⟨(R u45 Z2398 45),Z5715,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3326,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R (R Z4111 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1871,(R (R Z4968 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2586 49),Z6856,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u80 Z394 80),Z3589,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1383,Z4415,Z1383,Z1383⟩,⟨(R u109 Z2110 109),(R (R Z5045 u12 12) u76 76),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2764,Z7185,Z2764,Z2764⟩⟩,⟨⟨(R u80 Z823 80),Z3773,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1500,(R Z4616 u102 102),Z1500,Z1500⟩,⟨Z2245,Z5453,Z2245,Z2245⟩,⟨(R Z2942 u125 125),Z7512,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3075 u64 64),(R (R Z7711 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R Z1040 u88 88),(R (R Z4055 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1813 u103 103),Z4898,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u80 Z2474 80),(R Z5802 u102 102),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u14 Z267 14),Z3393,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1292 93),Z4212,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1948,(R (R Z4986 u12 12) u76 76),Z1948,Z1948⟩,⟨Z2633,Z6948,Z2633,Z2633⟩⟩,⟨⟨(R u14 Z478 14),Z3639,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1406,Z4467,Z1406,Z1406⟩,⟨Z2157,Z5221,Z2157,Z2157⟩,⟨(R u39 Z2793 39),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z894,Z3847,Z894,Z894⟩,⟨(R u93 Z1535 93),Z4690,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2276,Z5505,Z2276,Z2276⟩,⟨Z2972,(R (R Z7567 u24 24) u88 88),Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3101 u128 128),(R (R Z7753 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R Z1116 u24 24),(R (R Z4073 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1831,(R (R Z4934 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u113 Z2512 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z317,Z3460,Z317,Z317⟩,⟨Z1333,Z4266,Z1333,Z1333⟩,⟨(R u39 Z2033 39),(R (R (R Z5003 u12 12) u76 76) u102 102),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2669,(R (R Z7000 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R Z534 u12 12),Z3686,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1428,Z4515,Z1428,Z1428⟩,⟨Z2185,Z5302,Z2185,Z2185⟩,⟨Z2828,Z7307,Z2828,Z2828⟩⟩,⟨⟨Z930,Z3879,Z930,Z930⟩,⟨(R u93 Z1590 93),Z4731,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2313 109),Z5598,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2992,(R (R Z7626 u64 64) u128 128),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3030,(R (R Z7655 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z986,Z3996,Z986,Z986⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4810,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2361 109),Z5652,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z179,(R Z3237 u61 61),(R (R Z7816 u64 64) u128 128),Z179⟩,⟨Z1167,(R (R Z4099 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1859,(R (R Z4955 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z357,Z3540,Z357,Z357⟩,⟨Z1359,Z4359,Z1359,Z1359⟩,⟨Z2076,(R (R (R Z5026 u12 12) u76 76) u102 102),Z2076,Z2076⟩,⟨Z2743,(R (R Z7115 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3741,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),Z4584,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2231,(R Z5384 u102 102),Z2231,Z2231⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7397 u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3049,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R u1 Z42 1)⟩,⟨Z1018,Z4034,Z1018,Z1018⟩,⟨(R Z1760 u102 102),Z4856,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u109 Z2420 109),(R Z5721 u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3333,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R (R Z4115 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z4973 u12 12) u76 76),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3596,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z4432,Z1388,Z1388⟩,⟨(R u109 Z2122 109),(R (R Z5049 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2775,Z7204,Z2775,Z2775⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z3799,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1504 29),Z4658,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2253,Z5459,Z2253,Z2253⟩,⟨Z2953,(R (R Z7521 u64 64) u128 128),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3080,(R (R Z7731 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u29 Z1057 29),(R (R Z4061 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,(R (R Z4921 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2490 49),(R Z5809 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3417,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1307,Z4227,Z1307,Z1307⟩,⟨(R u39 Z1987 39),(R (R Z4990 u12 12) u76 76),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2646,Z6960,Z2646,Z2646⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3647,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1410,(R Z4480 u102 102),Z1410,Z1410⟩,⟨Z2162,Z5230,Z2162,Z2162⟩,⟨(R u39 Z2797 39),Z7246,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z906,Z3855,Z906,Z906⟩,⟨(R u29 Z1556 29),Z4712,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2285,Z5531,Z2285,Z2285⟩,⟨Z2978,(R (R Z7572 u24 24) u88 88),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3158,Z7769,(R u65 Z128 65)⟩,⟨(R Z1121 u24 24),(R (R Z4077 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1836,(R (R Z4938 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u113 Z2516 113),Z6756,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z321,Z3465,Z321,Z321⟩,⟨Z1341,Z4308,Z1341,Z1341⟩,⟨(R u39 Z2037 39),(R (R Z5008 u12 12) u76 76),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2674,Z7017,Z2674,Z2674⟩⟩,⟨⟨Z555,Z3706,Z555,Z555⟩,⟨Z1440,Z4532,Z1440,Z1440⟩,⟨Z2189,Z5312,Z2189,Z2189⟩,⟨(R Z2836 u103 103),(R (R Z7320 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z934,Z3883,Z934,Z934⟩,⟨(R u93 Z1594 93),(R (R Z4736 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2319 109),Z5604,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,(R (R Z7635 u24 24) u88 88),Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3034,(R (R Z7660 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z992,Z4003,Z992,Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4822,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5674 u102 102),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z3261 u125 125) u128 128),(R (R Z7832 u64 64) u128 128),(R Z188 u76 76)⟩,⟨(R Z1172 u24 24),(R (R Z4103 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1863,(R (R Z4960 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u113 Z2555 113),Z6839,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3564,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1368,Z4366,Z1368,Z1368⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z5037 u12 12) u76 76),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2749,Z7148,Z2749,Z2749⟩⟩,⟨⟨(R u80 Z757 80),Z3760,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z4596 u102 102),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2237,Z5409,Z2237,Z2237⟩,⟨(R u49 Z2907 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3055,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u65 Z62 65)⟩,⟨Z1025,Z4042,Z1025,Z1025⟩,⟨Z1765,Z4867,Z1765,Z1765⟩,⟨(R Z2456 u64 64),Z5743,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u14 Z255 14),Z3341,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1260 29),(R (R Z4119 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1931,(R (R Z4977 u12 12) u76 76),Z1931,Z1931⟩,⟨(R u113 Z2605 113),Z6884,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3616,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z4444,Z1393,Z1393⟩,⟨Z2138,(R (R Z5053 u12 12) u76 76),Z2138,Z2138⟩,⟨(R Z2783 u102 102),Z7216,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3823,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4666,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2265 u12 12),Z5469,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2961,(R (R Z7538 u64 64) u128 128),Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3087,Z7735,(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),(R (R Z4065 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R (R Z4925 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2499 49),(R Z5813 u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3424,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1317,Z4247,Z1317,Z1317⟩,⟨(R u39 Z1998 39),(R (R Z4995 u12 12) u76 76),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2660,(R (R Z6973 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z510 u78 78),Z3672,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1414,Z4502,Z1414,Z1414⟩,⟨Z2173,Z5234,Z2173,Z2173⟩,⟨Z2805,Z7250,Z2805,Z2805⟩⟩,⟨⟨Z921,Z3866,Z921,Z921⟩,⟨(R u29 Z1566 29),Z4719,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2294 u76 76),(R Z5558 u102 102),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2984,(R (R Z7587 u64 64) u128 128),Z2984,Z2984⟩⟩⟩,⟨⟨⟨Z141,(R Z3183 u61 61),Z7776,Z141⟩,⟨Z1139,(R (R Z4082 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1840,(R (R Z4942 u12 12) u76 76),Z1840,Z1840⟩,⟨(R u113 Z2521 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z332,Z3491,Z332,Z332⟩,⟨Z1345,Z4322,Z1345,Z1345⟩,⟨Z2041,(R (R (R Z5012 u12 12) u76 76) u102 102),Z2041,Z2041⟩,⟨Z2678,(R (R Z7030 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R Z560 u76 76),Z3715,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1446,Z4548,Z1446,Z1446⟩,⟨Z2198,Z5342,Z2198,Z2198⟩,⟨Z2840,(R (R Z7336 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z954,(R (R Z3898 u12 12) u76 76),Z954,Z954⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4740 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2330 45),Z5613,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3006,(R (R Z7639 u24 24) u88 88),Z3006,Z3006⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40032 ok40032)
